module

public import Formalization.Test

/-!
# Halving the information cost of a copy (Section 9)

The one-block estimate is uniform over all private channels satisfying the
length constraints. Its error can be made as small a fraction of b as
desired, before choosing the new thinning probability.
-/

@[expose] public section
noncomputable section
open Real Filter Finset
namespace Waterman

variable {α : Type} {μ ν : Law α} {ρ ε : ℝ} {b m n q : ℕ} {P Q : Law Input}
  {k : Input → Law Input}

theorem Law.AC.variational (h : μ.AC ν) (f : α → ℝ) {c : ℝ}
    (he : ν.E (fun x ↦ exp (f x)) ≤ exp c) :
    μ.E f ≤ μ.KL ν + c := by
  have ht := μ.H_bound (fun x ↦ log (ν.mass x) + f x) (c := c) (by
    rw [ν.sum_E] at he
    refine le_trans ?_ he
    refine le_trans (le_of_eq (sum_congr (s₁ := μ.supp) (s₂ := μ.supp) rfl ?_))
      (sum_le_sum_of_subset_of_nonneg h (fun x _ _ ↦ mul_nonneg (ν.mass_nonneg x) (exp_pos _).le))
    intro x hx
    rw [exp_add,exp_log ((Law.mem_supp _).mp (h hx))])
  rw [Law.E_add] at ht
  rw [Law.KL_eq]
  linarith

theorem eventually_absorb (c : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, c ≤ ε*n :=
  (Tendsto.const_mul_atTop hε (tendsto_natCast_atTop_atTop (R := ℝ))).eventually
    (eventually_ge_atTop c)

theorem charge_pooled (hε : 0 < ε) :
    ∀ᶠ b : ℕ in atTop, ∀ q m : ℕ, 0 < q → m ≤ 2*(b*q) →
      -ε*b ≤ charge (pooled m b q) := by
  have hr : 0 < ε/4 := by positivity
  filter_upwards [eventually_absorb (geomCost (ε/4)) (by positivity : 0 < ε/2)]
    with b hb q m hq hm
  have hx : (pooled m b q).E width ≤ 2*b := by
    apply le_of_mul_le_mul_left _ (Nat.cast_pos (α := ℝ) |>.mpr hq)
    rw [pooled_width_mean hq]
    have h : (m:ℝ) ≤ 2*((b:ℝ)*q) := by exact_mod_cast hm
    linarith
  have hi := charge_info (pooled m b q) (n := b) hr (fun _ hp ↦ pooled_width hq hp)
  change _ ≤ charge _ + ε/4*(pooled m b q).E width + _ at hi
  linarith [(pooled m b q).info_nonneg,mul_le_mul_of_nonneg_left hx hr.le]

def Local (b : ℕ) (k : Input → Law Input) := ∀ p : Input, p.2.length = b →
  ∀ z ∈ (k p).supp, z.2 = p.2 ∧ z.1.length ≤ p.1.length + b

theorem stat_lower {p z : Input} (hz : z ∈ Q.supp) (hy : z.2.length = b)
    (hx : z.1.length ≤ p.1.length + b) :
    (log (Q.mass z) + bits z)/2 ≤ statistic b Q z + excess b p := by
  rw [statistic,ite_eq_left hz,← min_add_add_right]
  apply le_min
  · have hl := log_nonpos (Q.mass_nonneg z) (Q.mass_le_one z)
    have hb := mul_le_mul_of_nonneg_left log2_le
      (show (0:ℝ) ≤ z.1.length + z.2.length by positivity)
    have he : (z.1.length:ℝ) ≤ p.1.length + b := by exact_mod_cast hx
    have hm : (↑(min p.1.length (2*b)):ℝ) ≤ 2*b := by exact_mod_cast min_le_right ..
    have hn : (↑(min p.1.length (2*b)):ℝ) ≤ p.1.length := by exact_mod_cast min_le_left ..
    rw [hy] at hb
    rw [bits,hy,excess,width]
    linarith [Nat.cast_nonneg (α := ℝ) b]
  · exact le_add_of_nonneg_right (excess_nonneg ..)

theorem Local.statistic (hk : Local b k) (hp : ∀ p ∈ P.supp, p.2.length = b) :
    charge (P.bind k)/2 ≤ (P.bind k).E (Waterman.statistic b (P.bind k)) + P.E (excess b) := by
  let Q := P.bind k
  have he : Q.E (fun z ↦ (log (Q.mass z) + bits z)/2) = charge Q/2 := by
    rw [Law.E_div,Law.E_add,charge,Law.H]
    ring
  change charge Q/2 ≤ Q.E _ + _
  rw [← he]
  change P.E _ ≤ P.E (fun p ↦ (k p).E (Waterman.statistic b Q)) + _
  rw [← Law.E_add]
  apply Law.E_le
  intro p h
  rw [← (k p).E_const (excess b p),← Law.E_add]
  apply Law.E_le
  intro z hz
  obtain ⟨e,l⟩ := hk p (hp p h) z hz
  exact stat_lower ((Law.mem_bind _).mpr ⟨p,h,hz⟩) (by rw [e,hp p h]) l

def diluted (t : Rate) (k : Input → Law Input) (p : Input) :=
  t.mix (Law.point p) (k p)

theorem bind_diluted (t : Rate) (P : Law Input) (k : Input → Law Input) :
    P.bind (diluted t k) = t.mix P (P.bind k) := by
  ext f
  simp only [Law.E_bind,diluted,Rate.E_mix,Law.E_point,Law.E_add,Law.mul_E]

theorem Local.diluted (hk : Local b k) (t : Rate) : Local b (Waterman.diluted t k) := by
  intro p hp z hz
  rcases t.mem_mix.mp hz with e|e
  · rw [Law.mem_point.mp e]
    exact ⟨rfl,by omega⟩
  · exact hk p hp z e

/-- The single-block bound (21) with an arbitrarily small linear error. -/
theorem halve_local (hr : 0 < ρ) (hε : 0 < ε) :
    ∀ᶠ b : ℕ in atTop, ∀ (hb : 0 < b) (q m : ℕ), 0 < q → Band ρ m (b*q) →
      ∀ k : Input → Law Input, Local b k →
        charge ((pooled m b q).bind (diluted (thinRate b hb) k)) - charge (pooled m b q)
          ≤ (thinRate b hb).s * (charge ((pooled m b q).bind k)/2 + ε*b) := by
  have hu : 0 < ε/3 := by positivity
  filter_upwards [log_budget hu,pooled_excess hr hu,charge_pooled hu] with b ht hx hc
  intro hb q m hq hm k hk
  let P := pooled m b q
  let t := thinRate b hb
  have hp := hm.upper hr
  have h₁ := (t.right P (P.bind k)).variational (statistic b (P.bind k))
    ((E_test hq hb hp (P.bind k)).trans ht)
  have h₂ := hk.statistic (P := P) (fun _ he ↦ pooled_width hq he)
  have h₃ := hx q m hq hm
  have h₄ := hc q m hq hp
  change P.E _ ≤ _ at h₃
  change _ ≤ charge P at h₄
  rw [bind_diluted]
  refine (t.charge_mix P (P.bind k)).trans (mul_le_mul_of_nonneg_left ?_ t.pos.le)
  change charge (P.bind k) - charge P - _ ≤ charge (P.bind k)/2 + _
  linarith only [h₁,h₂,h₃,h₄]

end Waterman
