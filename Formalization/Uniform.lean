module

public import Formalization.Gain

/-!
# The uniform coupling lemma (14)

Choose a single permitted length N, concatenate independent pairs of
lengths (floor(kN/v), N), and append independent fair tails. Rounding
at the two ends and the exponential probability bound are uniform in v.
-/

@[expose] public section
noncomputable section
open Filter Real
namespace Waterman

variable {k v a m N : ℕ} {ρ η g τ δ : ℝ} {P : Law Input}

theorem Band.weaken (h : Band ρ v k) (e : η ≤ ρ) : Band η v k := by
  have ht := mul_le_mul_of_nonneg_right e (Nat.cast_nonneg (α := ℝ) k)
  constructor <;> linarith [h.low,h.high]

theorem mean_delta_le (hρ : ρ ≤ 1/2) (hN : 0 < N)
    (h : ∀ m, Band ρ m N → MeanCoupling η δ m N) : δ ≤ 1 := by
  have he := mul_le_mul_of_nonneg_right hρ (Nat.cast_nonneg (α := ℝ) N)
  obtain ⟨C,hC,_,hc⟩ := h N ⟨by linarith,by linarith⟩
  have ht : C.E score ≤ N := by
    apply C.E_le_const
    intro p hp
    exact (L_le_right ..).trans_eq (congrArg Nat.cast (mem_U.mp (hC.right hp)))
  exact le_of_mul_le_mul_right (by linarith [G_nonneg N N]) (Nat.cast_pos (α := ℝ) |>.mpr hN)

structure Fit (ρ : ℝ) (k v N m a : ℕ) : Prop where
  band : Band (ρ/8) m N
  first : a*m ≤ k
  second : a*N ≤ v
  large : (k:ℝ) ≤ 4*(a*N:ℝ)
  loss : (k:ℝ) - a*m + (v-a*N) ≤ a + 3*N

theorem fit_exists (hr : 0 < ρ) (hN : 0 < N) (hl : 1 ≤ ρ/8*N)
    (hk : 4*N ≤ k) (hv : Band ρ v k) :
    ∃ m a, Fit ρ k v N m a := by
  have h₀ := hv.lower hr
  have h₁ : (k:ℝ) ≤ 2*v := by exact_mod_cast h₀
  have hv' : (0:ℝ) < v := Nat.cast_pos.mpr (by omega)
  let a := v/N
  let m := ⌊(k:ℝ)*N/v⌋₊
  have ha : a*N ≤ v := Nat.div_mul_le_self _ _
  have hb : v < a*N + N := by
    rw [Nat.mul_comm a,← Nat.mul_succ]
    exact Nat.lt_mul_div_succ v hN
  have he : (a:ℝ)*N ≤ v := by exact_mod_cast ha
  have hh : (v:ℝ) < a*N + (N:ℝ) := by exact_mod_cast hb
  have hm : (m:ℝ)*v ≤ (k:ℝ)*N := (le_div_iff₀ hv').mp (Nat.floor_le (by positivity))
  have hm' : (k:ℝ)*N < ((m:ℝ)+1)*v := (div_lt_iff₀ hv').mp (Nat.lt_floor_add_one _)
  have ht := hv.inverse hr
  have hN' : (0:ℝ) < N := by positivity
  refine ⟨m,a,⟨?_,?_,ha,?_,?_⟩⟩
  · constructor
    · apply le_of_mul_le_mul_right _ hv'
      linarith only [hm',mul_le_mul_of_nonneg_right ht.low hN'.le,
        mul_le_mul_of_nonneg_right hl hv'.le]
    · apply le_of_mul_le_mul_right _ hv'
      linarith only [hm,mul_le_mul_of_nonneg_right ht.high hN'.le,
        mul_nonneg (mul_nonneg hr.le hN'.le) hv'.le]
  · have e : (a:ℝ)*m ≤ k := by
      apply le_of_mul_le_mul_right _ hN'
      linarith only [hm,mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α := ℝ) m)]
    exact_mod_cast e
  · exact_mod_cast (show k ≤ 4*(a*N) by omega)
  · apply le_of_mul_le_mul_right _ hv'
    linarith only [mul_le_mul_of_nonneg_left hm'.le (Nat.cast_nonneg (α := ℝ) a),
      mul_le_mul_of_nonneg_left h₁ (show 0 ≤ (v:ℝ)-a*N by linarith),
      mul_le_mul_of_nonneg_left hh.le hv'.le]

def padded (P : Law Input) (a k v m N : ℕ) :=
  catLaw (copies P a) (pair (k-a*m) (v-a*N))

theorem Fit.padded_couples (h : Fit ρ k v N m a) (hp : Couples P (U m) (U N)) :
    Couples (padded P a k v m N) (U k) (U v) := by
  have he := (hp.repeated a).cat (Couples.prod (U (k-a*m)) (U (v-a*N)))
  rwa [Nat.add_sub_of_le h.first,Nat.add_sub_of_le h.second] at he

theorem padded_info (hp : Couples P (U m) (U N)) (a k v : ℕ) :
    (padded P a k v m N).info ≤ a*P.info := by
  have he := (hp.repeated a).info_cat (Couples.prod (U (k-a*m)) (U (v-a*N)))
  change _ ≤ _ + (pair _ _).info at he
  rw [info_pair,add_zero] at he
  exact he.trans (hp.info_repeated _)

theorem padded_mgf (hp : Couples P (U m) (U N)) (a k v : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    (padded P a k v m N).E (fun p ↦ exp (s*(a*P.E score-score p))) ≤
      exp (a*(s^2*N^2/2)) := by
  refine le_trans ?_ (hp.mgf a hs)
  rw [padded,E_catLaw]
  apply Law.E_mono
  intro p
  apply Law.E_le_const
  intro z _
  apply exp_le_exp.mpr
  have he : score p + score z ≤ score (concat p z) := L_append ..
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left
    (le_trans (le_add_of_nonneg_right (L_nonneg z.1 z.2)) he) _) hs


theorem Fit.threshold (h : Fit ρ k v N m a) (hg : g ≤ δ/64)
    (hδ : 0 < δ) (hn : 8 ≤ δ*N) (hk : 96*N ≤ δ*k)
    (he : G m N + δ*N ≤ P.E score) :
    G k v + 4*g*k ≤ a*P.E score - δ/2*(a*N:ℝ) := by
  have ht := G_lip h.first h.second
  rw [G_mul] at ht
  push_cast at ht
  linarith only [ht,h.loss,hk,mul_le_mul_of_nonneg_left h.large hδ.le,
    mul_le_mul_of_nonneg_right hg (Nat.cast_nonneg (α := ℝ) k),
    mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg (α := ℝ) a),
    mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α := ℝ) a)]

theorem Fit.tail (h : Fit ρ k v N m a) (hp : Couples P (U m) (U N)) (hδ : 0 < δ)
    (hN : 0 < N) (ht : G k v + 4*g*k ≤ a*P.E score - δ/2*(a*N:ℝ)) :
    (padded P a k v m N).P (fun p ↦ score p < G k v + 4*g*k) ≤
      exp (-(δ^2/(32*N)*k)) := by
  let s := δ/(2*N)
  have hs : 0 < s := by unfold s; positivity
  let Q := padded P a k v m N
  let u := δ/2*(a*N:ℝ)
  have hb : exp (s*u) * Q.P (fun p ↦ score p < G k v + 4*g*k) ≤
      exp (a*(s^2*N^2/2)) := by
    refine le_trans (Q.markov (fun _ _ ↦ (exp_pos _).le) ?_) (padded_mgf hp a k v hs.le)
    intro p _ he
    exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (show u ≤ a*P.E score-score p by unfold u; linarith) hs.le)
  apply le_of_mul_le_mul_left (hb.trans ?_) (exp_pos (s*u))
  rw [← exp_add,exp_le_exp]
  unfold s u
  field_simp
  linarith only [h.large]

/-- A coupling whose two marginals are uniform and whose upper-tail
event for LCS is typical under the coupling. -/
structure Strong (η g c : ℝ) (k v : ℕ) (Q : Law Input) : Prop where
  laws : Couples Q (U k) (U v)
  info : Q.info ≤ η*g*k
  tail : Q.P (fun p ↦ score p < G k v + 4*g*k) ≤ exp (-(c*k))

/-- The uniform coupling lemma (14), with an arbitrary upper bound on g. -/
theorem uniform_coupling (hr : 0 < ρ) (hη : 0 < η) (hτ : 0 < τ) :
    ∃ g c : ℝ, 0 < g ∧ g ≤ τ ∧ 0 < c ∧ ∀ᶠ k : ℕ in atTop, ∀ v : ℕ, Band ρ v k →
      ∃ Q : Law Input, Strong η g c k v Q := by
  let r := min ρ (1/4)
  let t := min τ (1/64)
  have h₁ : 0 < r := by unfold r; positivity
  have h₂ : 0 < t := by unfold t; positivity
  obtain ⟨δ,hδ,h⟩ := mean_coupling (by positivity : 0 < r/8) (by positivity : 0 < η*t/2)
  obtain ⟨N₀,h₀⟩ := eventually_atTop.1 (((eventually_absorb 1 (by positivity : 0 < r/8)).and
    (eventually_absorb 8 hδ)).and (eventually_gt_atTop 0))
  obtain ⟨N,hN₀,hN⟩ := h N₀
  obtain ⟨⟨h₃,h₄⟩,h₅⟩ := h₀ N hN₀
  have hu := mean_delta_le (by linarith [show r ≤ 1/4 from min_le_right ..]) h₅ hN
  refine ⟨t*δ,δ^2/(32*N),mul_pos h₂ hδ,
    (mul_le_of_le_one_right h₂.le hu).trans (min_le_left ..),by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (4*N),eventually_absorb (96*N) hδ] with k hk h₆ v hv
  obtain ⟨m,a,hf⟩ := fit_exists h₁ h₅ h₃ hk (hv.weaken (min_le_left ..))
  obtain ⟨P,hP,hI,hE⟩ := hN m hf.band
  have hg : t*δ ≤ δ/64 := by
    linarith [mul_le_mul_of_nonneg_right (show t ≤ 1/64 from min_le_right ..) hδ.le]
  refine ⟨_,hf.padded_couples hP,?_,hf.tail hP hδ h₅ (hf.threshold hg hδ h₄ h₆ hE)⟩
  refine (padded_info hP a k v).trans ?_
  have ha : (a:ℝ)*N ≤ 2*k := by exact_mod_cast hf.second.trans (hv.upper hr)
  linarith only [mul_le_mul_of_nonneg_left hI (Nat.cast_nonneg (α := ℝ) a),
    mul_le_mul_of_nonneg_left ha (mul_pos (mul_pos hη h₂) hδ).le]

end Waterman
