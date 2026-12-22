module

public import Formalization.Reduction
public import Formalization.Trial

/-!
# Choice of the shorter and longer blocks

A symmetric additive perturbation of both lengths is convenient on the
integer lattice. The slack in the renewal estimate allows this choice.
-/

@[expose] public section
noncomputable section
open Filter Real
namespace Waterman

variable {m n k v : ℕ} {β d ρ : ℝ}

theorem gamma_lower : 2/3 + 4/10000 ≤ gamma := by
  have hf : freq 3 = 1/128 := by norm_num [freq, timeout]
  have h := renewal_shape 3 64 127 (by norm_num [hf])
  have e := G_plane 64 127
  rw [hf] at h
  norm_num at h e
  linarith

theorem gamma_upper : gamma ≤ 1 := by simpa [gamma] using G_le_left 1 1

theorem G_chord_half (hm : m ≤ n) (hn : n ≤ 2*m) :
    ((m:ℝ)+n)/3 + (2*m-n)*(gamma-2/3) ≤ G m n := by
  have h := G_super (2*m-n) (2*m-n) ((n-m)*1) ((n-m)*2)
  rw [show 2*m-n+(n-m)*1 = m by omega, show 2*m-n+(n-m)*2 = n by omega, G_diag,
    G_mul, G_one_two, Nat.cast_sub hn, Nat.cast_sub hm] at h
  push_cast at h
  linarith

theorem G_chord (hm : n ≤ 2*m) (hn : m ≤ 2*n) :
    ((m:ℝ)+n)/3 ≤ G m n := by
  cases le_total m n with
  | inl h =>
    have he : (n:ℝ) ≤ 2*m := by exact_mod_cast hm
    nlinarith only [G_chord_half h hm, mul_nonneg (sub_nonneg.mpr he)
      (show 0 ≤ gamma - 2/3 by linarith [gamma_lower])]
  | inr h =>
    rw [G_comm]
    have he : (m:ℝ) ≤ 2*n := by exact_mod_cast hn
    nlinarith only [G_chord_half h hn, mul_nonneg (sub_nonneg.mpr he)
      (show 0 ≤ gamma - 2/3 by linarith [gamma_lower])]

theorem G_interior (hr : 0 < ρ) (hm : (1/2+ρ)*n ≤ (m:ℝ)) (hn : (m:ℝ) ≤ (2-ρ)*n) :
    ((m:ℝ)+n)/3 + ρ*n/2500 ≤ G m n := by
  have hp : 0 ≤ ρ*n := by positivity
  have h₁ : n ≤ 2*m := by exact_mod_cast (show (n:ℝ) ≤ 2*m by linarith)
  have h₂ : m ≤ 2*n := by exact_mod_cast (show (m:ℝ) ≤ 2*n by linarith)
  rcases le_total m n with h|h
  · have e := mul_le_mul_of_nonneg_left gamma_lower (show 0 ≤ 2*(m:ℝ)-n by linarith)
    linarith only [hp,hm,G_chord_half h h₁,e]
  · rw [G_comm]
    have e := mul_le_mul_of_nonneg_left gamma_lower (show 0 ≤ 2*(n:ℝ)-m by linarith)
    linarith only [hn,G_chord_half h h₂,e]

theorem mean_interior (hr : 0 < ρ) :
    ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, (1/2+ρ)*n ≤ (m:ℝ) → (m:ℝ) ≤ (2-ρ)*n →
      ((m:ℝ)+n)/3 + ρ*n/5000 ≤ M m n := by
  filter_upwards [shape_approx 2 (show 0 < ρ/5000 by positivity)] with n hg
  intro m hm hn
  have h : m ≤ 2*n := by exact_mod_cast (show (m:ℝ) ≤ 2*n by nlinarith)
  linarith [G_interior hr hm hn, hg m h n (by omega)]

/-- The number of letters by which we perturb the block length in either direction. -/
def step (d : ℝ) (k : ℕ) := ⌊d*k/4⌋₊
def shorter (d : ℝ) (k : ℕ) := k - step d k
def longer (d : ℝ) (k : ℕ) := k + step d k
def tol (β d : ℝ) := β*d/1000

theorem step_upper (hd : 0 < d) (k : ℕ) : (step d k:ℝ) ≤ d*k/4 :=
  Nat.floor_le (by positivity)

theorem step_lower (hd : 0 < d) :
    ∀ᶠ k : ℕ in atTop, d*k/8 ≤ (step d k:ℝ) := by
  have ht := Tendsto.const_mul_atTop hd (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [ht.eventually (eventually_ge_atTop 8)] with k hk
  change 8 ≤ d*(k:ℝ) at hk
  unfold step
  linarith [Nat.lt_floor_add_one (d*k/4)]

theorem step_small (hd : 0 < d) (hd' : d ≤ 1/4) (k : ℕ) :
    16 * step d k ≤ k := by
  have : 16 * (step d k:ℝ) ≤ k := by
    linarith [step_upper hd k, mul_le_mul_of_nonneg_right hd' (Nat.cast_nonneg (α := ℝ) k)]
  exact_mod_cast this

theorem step_grows (hd : 0 < d) : Tendsto (step d) atTop atTop := by
  apply tendsto_atTop.2
  intro n
  have ht := Tendsto.const_mul_atTop hd (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [step_lower hd, ht.eventually (eventually_ge_atTop (8*(n:ℝ)))] with k h e
  change 8*(n:ℝ) ≤ d*k at e
  exact_mod_cast (show (n:ℝ) ≤ step d k by linarith)

theorem longer_grows (d : ℝ) : Tendsto (longer d) atTop atTop :=
  tendsto_atTop_mono (fun _ ↦ Nat.le_add_right _ _) tendsto_id

theorem shorter_grows (hd : 0 < d) (hd' : d ≤ 1/4) : Tendsto (shorter d) atTop atTop :=
  tendsto_atTop_mono (fun k ↦ by unfold shorter; have := step_small hd hd' k; omega) (step_grows hd)

/-- (11) with constants chosen to allow the comparison errors on both sides. -/
structure ScaleOK (β d : ℝ) (k : ℕ) : Prop where
  low : ∀ v : ℕ, (v:ℝ) ≤ (1/2+d/4)*k →
    (v:ℝ) + 5*tol β d*k ≤ M (shorter d k) v + β*step d k
  high : ∀ v : ℕ, (2-d/4)*k ≤ (v:ℝ) →
    (k:ℝ) + (1-β)*step d k + 5*tol β d*k ≤ M (longer d k) v
  gap : InteriorGap k (d/4) (tol β d)

theorem choose_scale (hb : 0 < β) (hb' : β ≤ 1) :
    ∃ d : ℝ, 0 < d ∧ d ≤ 1/4 ∧ ∀ᶠ k : ℕ in atTop, ScaleOK β d k := by
  obtain ⟨d,hd,hd',h⟩ := near_embedding (show 0 < β/100 by positivity)
  have ht : 0 < tol β d := by unfold tol; positivity
  refine ⟨d,hd,hd',?_⟩
  filter_upwards [shape_approx 2 ht, step_lower hd] with k hg hl
  have hs := step_small hd hd' k
  have hu := step_upper hd k
  have hl' := mul_le_mul_of_nonneg_left hl hb.le
  have hk : 0 ≤ (k:ℝ) := Nat.cast_nonneg _
  have hk' := mul_le_mul_of_nonneg_right hd' hk
  have h₀ : 0 ≤ d*k := by positivity
  have h₁ : 0 ≤ β*d*k := by positivity
  have hk₂ := mul_le_mul_of_nonneg_right hb' h₀
  have hh : (shorter d k:ℝ) = k - (step d k:ℝ) := Nat.cast_sub (by omega)
  have hll : (longer d k:ℝ) = k + (step d k:ℝ) := Nat.cast_add _ _
  constructor
  · intro v hv
    have hv' : v ≤ k := by exact_mod_cast (show (v:ℝ) ≤ k by linarith)
    have he : 2*(v:ℝ) ≤ (shorter d k:ℝ) + 2*d*v := by
      rcases le_total (v:ℝ) ((k:ℝ)/2) with e|e
      · have ha := mul_le_mul_of_nonneg_left e (show 0 ≤ 1-d by linarith)
        linarith
      · linarith [mul_le_mul_of_nonneg_left e hd.le]
    have ha := h v (shorter d k) he
    rw [G_comm] at ha
    have hc := hg (shorter d k) (by unfold shorter; omega) v (by omega)
    have hdv := mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ) |>.mpr hv')
      (show 0 ≤ β*d by positivity)
    unfold tol at *
    linarith only [ha,hc,hdv,hl',h₁]
  · intro v hv
    let w := min v (2*k)
    have hw : (2-d/4)*k ≤ (w:ℝ) := by
      unfold w
      rw [Nat.cast_min, Nat.cast_mul, Nat.cast_ofNat]
      exact le_min hv (by linarith)
    have he : 2*(longer d k:ℝ) ≤ (w:ℝ) + 2*d*longer d k := by
      linarith [mul_le_mul_of_nonneg_left (show (k:ℝ) ≤ longer d k by rw [hll]; simp) hd.le]
    have ha := h (longer d k) w he
    have hc := hg (longer d k) (by unfold longer; omega) w (min_le_right ..)
    have he' := mul_le_mul_of_nonneg_left (show (longer d k:ℝ) ≤ 2*k by linarith)
      (show 0 ≤ β*d by positivity)
    have hm := M_mono (le_refl (longer d k)) (show w ≤ v from min_le_left ..)
    unfold tol at *
    linarith only [ha,hc,he',hl',h₁,hll,hm]
  · intro v hv hv'
    have hm : k ≤ 2*v := by exact_mod_cast (show (k:ℝ) ≤ 2*v by linarith)
    have hn : v ≤ 2*k := by exact_mod_cast (show (v:ℝ) ≤ 2*k by linarith)
    have he := hg k (by omega) v hn
    unfold tol at *
    linarith only [he, G_chord hn hm, hv', hk₂, h₀]

/-- The three one-sided bounds used in (10). -/
structure PriceBounds (β d : ℝ) (k i : ℕ) (p : Input) : Prop where
  short : B p i k (shorter d k) + β*step d k ≤ L p.1 p.2 + tol β d*k
  long : B p i k (longer d k) ≤ L p.1 p.2 + (1-β)*step d k + tol β d*k
  center : B p i k k ≤ L p.1 p.2 + tol β d*k

theorem PriceBounds.priced {i : ℕ} {p : Input} (hb : PriceBounds β d k i p)
    (hs : ScaleOK β d k) : Priced k (shorter d k) (longer d k) (d/4) (tol β d) i p where
  low v hv := by linarith only [hs.low v hv, hb.short]
  high v hv := by linarith only [hs.high v hv, hb.long]
  center := hb.center

end Waterman
