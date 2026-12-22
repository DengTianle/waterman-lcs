module

public import Formalization.Slack

/-!
# Prices for inserting or deleting letters (Section 4)

An equivalent way to get the two one-sided prices is to delete the first
extra letters of the long word, and to give the newly inserted letters in
the short word the piece assigned to its first quarter-step. The former
loses at most the matches in the deleted segment. The latter gains the
unmatched letters of the second word, up to the greedy embedding error.
-/

@[expose] public section
noncomputable section
open Real Filter Finset
namespace Waterman

variable {m n k i q a t : ℕ} {p : Input} {w u x y : Word} {σ β d ε : ℝ}

def replaced (p : Input) (i k : ℕ) (w : Word) : Input := (splice p.1 i k w,p.2)

/-- Probability, conditional on the outside of the block, that too few
letters are unmatched in the first `q` positions of a fresh `a`-block. -/
def risk (σ : ℝ) (k a q i : ℕ) (p : Input) :=
  (U a).P fun w ↦ Tight σ q i (replaced p i k w)

theorem E_replacement (h : i+k ≤ m) (n a : ℕ) (f : Input → ℝ) :
    (pair m n).E (fun p ↦ (U a).E fun w ↦ f (replaced p i k w)) =
    (pair (m-k+a) n).E f := by
  simp only [E_pair,replaced]
  rw [(U m).comm (U n)]
  have hi : i+a ≤ m-k+a := by omega
  have he : m-k+a-(i+a) = m-(i+k) := by omega
  conv_rhs => rw [Law.comm]
  apply Law.E_congr
  intro y _
  rw [Law.comm]
  simp_rw [E_splice h _ (fun x ↦ f (x,y))]
  rw [Law.comm, E_split_three hi, he]

theorem E_risk (h : i+k ≤ n) (a q : ℕ) (σ : ℝ) :
    (pair n n).E (risk σ k a q i) = (pair (n-k+a) n).P (Tight σ q i) :=
  E_replacement h n a (fun p ↦ ind (Tight σ q i p))

theorem Slack.risk_rare (hσ : Slack σ) (A Q : ℕ → ℕ) (hg : Tendsto Q atTop atTop)
    (hqa : ∀ k, Q k ≤ A k) (hε : 0 < ε) :
    Rare (fun k i p ↦ ε < risk σ k (A k) (Q k) i p) := by
  intro δ hδ
  filter_upwards [hg.eventually (hσ (ε*δ) (by positivity))] with k hk
  filter_upwards [hk (k+A k),eventually_ge_atTop k] with n hn hn'
  have h := hn (n-k+A k) (by omega) (by omega)
  apply le_of_mul_le_mul_left _ hε
  rw [← mul_assoc]
  unfold rows
  rw [mul_sum]
  refine le_trans ?_ h
  have hs : starts n k ⊆ starts (n-k+A k) (Q k) := by
    intro i hi
    rw [mem_starts] at *
    have := hqa k
    omega
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ ↦ Law.P_nonneg _ _))
  apply sum_le_sum
  intro i hi
  rw [← E_risk (mem_starts.mp hi)]
  exact Law.markov _ (fun _ _ ↦ Law.P_nonneg _ _) (fun _ _ h ↦ h.le)

theorem center_tail (h : i+k ≤ n) (hε : 0 < ε) :
    (pair n n).P (fun p ↦ L p.1 p.2 + ε*k < B p i k k) ≤ exp (-(ε^2*k)) := by
  unfold Law.P
  rw [E_pair, E_split_three h]
  apply Law.E_le_const
  intro a ha
  rw [Law.comm]
  apply Law.E_le_const
  intro b _
  rw [Law.comm]
  apply Law.E_le_const
  intro y _
  let f := fun w ↦ L (a ++ w ++ b) y
  have hb := (bitLip_sandwich k a b y).unit.lower (s := 2*ε) (by positivity) (ε*k)
  refine le_trans ?_ (hb.trans (exp_le_exp.mpr (by nlinarith [mul_nonneg (sq_nonneg ε) (Nat.cast_nonneg (α := ℝ) k)])))
  unfold Law.P
  apply Law.E_le
  intro u hu
  apply ind_mono
  dsimp only [B, f]
  simp only [splice_eq _ _ _ _ (mem_U.mp ha) (mem_U.mp hu)]
  intro e
  linarith

theorem center_rare (hε : 0 < ε) :
    Rare (fun k i p ↦ L p.1 p.2 + ε*k < B p i k k) :=
  Rare.of_uniform (exp_decay (sq_pos_of_pos hε))
    (Eventually.of_forall fun _ ↦ Eventually.of_forall fun _ _ hi ↦ center_tail (mem_starts.mp hi) hε)

/-- Remove an entire segment but keep the rest of the optimal path. -/
theorem drop_segment (p : Input) (hi : i+t ≤ p.1.length) :
    L p.1 p.2 ≤ L (p.1.take i ++ p.1.drop (i+t)) p.2 + blockScore p i t := by
  have h : height p i + L (p.1.drop (i+t)) (p.2.drop (J p (i+t))) ≤
      L (p.1.take i ++ p.1.drop (i+t)) p.2 := by
    refine le_trans (L_append ..) (L_mono (.refl _) ?_)
    have e := piece_decomp p i t
    conv_rhs => rw [e]
    exact (List.sublist_append_left ..).append_right _
  linarith only [optimal_segment hi,h]

/-- Insert a word immediately before the segment and ignore the original
letters of that segment. -/
theorem insert_segment (p : Input) (hi : i+q ≤ p.1.length) (t : ℕ) :
    L p.1 p.2 - blockScore p i q + fresh t (piece p i q) ≤ B p i 0 t := by
  have h := keep_cuts p i 0 t (piece_decomp p i q)
  have e : L (p.1.drop (i+q)) (p.2.drop (J p (i+q))) ≤
      L (p.1.drop (i+0)) (p.2.drop (J p (i+q))) :=
    L_mono (List.drop_sublist_drop_left _ (by omega)) (.refl _)
  have hs := optimal_segment hi
  unfold height at hs
  linarith only [h,e,hs]

theorem delete_ineq (hσ' : σ ≤ 1) (p : Input) (hi : i+t ≤ p.1.length) :
    L p.1 p.2 ≤ L (p.1.take i ++ p.1.drop (i+t)) p.2 + (1-σ)*t +
      t * ind (Tight σ t i p) := by
  by_cases h : Tight σ t i p
  · rw [ind_of_true h, mul_one]
    linarith only [drop_segment p hi,blockScore_left p i t,
      mul_le_mul_of_nonneg_right hσ' (Nat.cast_nonneg (α := ℝ) t)]
  · rw [ind_of_false h,mul_zero]
    have he := (not_lt.mp h).trans (min_le_left ..)
    linarith only [drop_segment p hi,he]

theorem insert_ineq (hσ : 0 < σ) (hσ' : σ ≤ 1) (p : Input) (hi : i+t/4 ≤ p.1.length)
    (ht : 8 ≤ t) (herr : √(t:ℝ)/2 ≤ σ*t/16) :
    L p.1 p.2 + (σ/16)*t ≤ B p i 0 t + t * ind (Tight σ (t/4) i p) := by
  by_cases h : Tight σ (t/4) i p
  · rw [ind_of_true h,mul_one]
    have hm : L p.1 p.2 ≤ B p i 0 t := by
      apply Law.const_le_E
      intro w _
      apply L_mono _ (.refl _)
      unfold splice
      rw [Nat.add_zero]
      have e := (List.sublist_append_left (p.1.take i) w).append_right (p.1.drop i)
      rwa [List.take_append_drop] at e
    linarith [mul_le_mul_of_nonneg_right hσ' (Nat.cast_nonneg (α := ℝ) t),
      Nat.cast_nonneg (α := ℝ) t]
  · rw [ind_of_false h,mul_zero,add_zero]
    have e := le_min_iff.mp (not_lt.mp h)
    have h₁ : (t:ℝ) ≤ 8*(↑(t/4):ℝ) := by exact_mod_cast (show t ≤ 8*(t/4) by omega)
    have h₂ : 4*(↑(t/4):ℝ) ≤ t := by exact_mod_cast (show 4*(t/4) ≤ t by omega)
    have hm : blockScore p i (t/4) + σ*t/8 ≤
        min ((piece p i (t/4)).length:ℝ) ((t:ℝ)/2) := by
      have h₃ := mul_le_mul_of_nonneg_left h₁ hσ.le
      apply le_min
      · linarith only [e.2, h₃]
      · linarith only [e.1,h₂,h₃,Nat.cast_nonneg (α := ℝ) t]
    linarith only [hm, herr, fresh_greedy t (piece p i (t/4)),insert_segment p hi t]

theorem delete_avg (hσ' : σ ≤ 1) (p : Input) (hi : i+k ≤ p.1.length) (t : ℕ) :
    B p i k (k+t) ≤ B p i k k + (1-σ)*t + t*risk σ k (k+t) t i p := by
  let f := fun w ↦ L (splice p.1 i k w) p.2
  have e : B p i k k = (U (k+t)).E (fun u ↦ f (u.drop t)) := by
    rw [Nat.add_comm k t,E_append]
    refine Eq.symm (Eq.trans ?_ ((U t).E_const (B p i k k)))
    apply Law.E_congr
    intro w hw
    simp only [← mem_U.mp hw, List.drop_left]
    rfl
  rw [e,risk,Law.P,← Law.mul_E,← (U (k+t)).E_const ((1-σ)*t), ← Law.E_add, ← Law.E_add]
  unfold B
  apply Law.E_le
  intro w hw
  let z := replaced p i k w
  have hx : (p.1.take i).length = i := List.length_take_of_le (by omega)
  have hv : w.length = k+t := mem_U.mp hw
  have hfit : i+t ≤ z.1.length := by simp [z,replaced,splice,hx,hv]; omega
  have he : z.1.take i ++ z.1.drop (i+t) = splice p.1 i k (w.drop t) := by
    let a := p.1.take i
    let b := p.1.drop (i+k)
    change (a ++ w ++ b).take i ++ (a ++ w ++ b).drop (i+t) = a ++ w.drop t ++ b
    have le : i + t ≤ (a ++ w).length := by rw [List.length_append,hv]; unfold a; omega
    have et : (a ++ w ++ b).take i = a := by rw [List.append_assoc,← show a.length = i from hx,List.take_left]
    rw [et, List.drop_append_of_le_length le, List.drop_append, List.drop_eq_nil_of_le
      (by rw [show a.length = i from hx]; omega), List.nil_append, show a.length = i from hx,
      Nat.add_sub_cancel_left, List.append_assoc]
  have h := delete_ineq hσ' z hfit
  rw [he] at h
  exact h

theorem insert_avg (hσ : 0 < σ) (hσ' : σ ≤ 1) (p : Input) (hi : i+k ≤ p.1.length)
    (hak : a+t = k) (ha : t/4 ≤ a) (ht : 8 ≤ t) (herr : √(t:ℝ)/2 ≤ σ*t/16) :
    B p i k a + (σ/16)*t ≤ B p i k k + t*risk σ k a (t/4) i p := by
  have e : B p i k k = (U a).E fun w ↦ B (replaced p i k w) i 0 t := by
    unfold B
    have e₁ : U k = U (t+a) := by rw [Nat.add_comm t, hak]
    rw [e₁, E_append, Law.comm]
    apply Law.E_congr
    intro w hw
    apply Law.E_congr
    intro v _
    let s := p.1.take i
    let b := p.1.drop (i+k)
    have hx : s.length = i := List.length_take_of_le (by omega)
    change L (s ++ (v++w) ++ b) p.2 = L (splice (s ++ w ++ b) i 0 v) p.2
    rw [splice,Nat.add_zero, List.append_assoc s w b, ← hx, List.take_left, List.drop_left]
    simp only [List.append_assoc]
  rw [e, risk, Law.P, ← Law.mul_E, ← Law.E_add]
  conv_lhs => rhs; rw [← (U a).E_const ((σ/16)*t)]
  rw [B,← Law.E_add]
  apply Law.E_le
  intro w hw
  apply insert_ineq hσ hσ' (replaced p i k w) _ ht herr
  simp [replaced,splice,mem_U.mp hw,List.length_take_of_le (show i ≤ p.1.length by omega)]
  omega


theorem quarter_grows : Tendsto (fun t : ℕ ↦ t/4) atTop atTop := by
  refine tendsto_atTop.2 fun a ↦ ?_
  filter_upwards [eventually_ge_atTop (4*a)] with t ht
  omega

theorem sqrt_error (hσ : 0 < σ) : ∀ᶠ t : ℕ in atTop, √(t:ℝ)/2 ≤ σ*t/16 := by
  have ht := Tendsto.const_mul_atTop (sq_pos_of_pos hσ) (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [ht.eventually (eventually_ge_atTop 64)] with t he
  change 64 ≤ σ^2*t at he
  rw [div_le_iff₀ (by norm_num : (0:ℝ) < 2), sqrt_le_iff]
  exact ⟨by positivity, by linarith [mul_le_mul_of_nonneg_right he (Nat.cast_nonneg (α := ℝ) t)]⟩

theorem price_bounds_of_small_risk (hσ : 0 < σ) (hσ' : σ ≤ 1) (hd : 0 < d) (hd' : d ≤ 1/4)
    (ht : 8 ≤ step d k) (he : √(step d k:ℝ)/2 ≤ σ*step d k/16)
    (hi : i+k ≤ p.1.length)
    (hs : risk σ k (shorter d k) (step d k/4) i p ≤ tol (σ/16) d/2)
    (hl : risk σ k (longer d k) (step d k) i p ≤ tol (σ/16) d/2)
    (hc : B p i k k ≤ L p.1 p.2 + tol (σ/16) d/2*k) :
    PriceBounds (σ/16) d k i p := by
  have hk := step_small hd hd' k
  have hv : (step d k:ℝ) ≤ k := by exact_mod_cast (show step d k ≤ k by omega)
  have hp : 0 ≤ tol (σ/16) d/2 := by unfold tol; positivity
  have h₁ := mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α := ℝ) (step d k))
  have h₂ := mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) (step d k))
  have h₃ := mul_le_mul_of_nonneg_left hv hp
  constructor
  · have ha := insert_avg (a := shorter d k) hσ hσ' p hi
      (t := step d k) (by unfold shorter; omega) (by unfold shorter; omega) ht he
    linarith only [ha,hc,h₁,h₃]
  · have ha := delete_avg hσ' p hi (step d k)
    unfold longer at *
    linarith only [ha,hc,h₂,h₃,mul_nonneg hσ.le (Nat.cast_nonneg (α := ℝ) (step d k))]
  · linarith [mul_nonneg hp (Nat.cast_nonneg (α := ℝ) k)]

theorem price_bounds_rare (hσ : 0 < σ) (hσ' : σ ≤ 1) (hg : Slack σ)
    (hd : 0 < d) (hd' : d ≤ 1/4) : Rare (fun k i p ↦ ¬ PriceBounds (σ/16) d k i p) := by
  have ht : 0 < tol (σ/16) d/2 := by unfold tol; positivity
  have hs := hg.risk_rare (shorter d) (fun k ↦ step d k/4) (quarter_grows.comp (step_grows hd))
    (by intro k; have := step_small hd hd' k; unfold shorter; omega) ht
  have hl := hg.risk_rare (longer d) (step d) (step_grows hd)
    (by intro k; unfold longer; omega) ht
  intro ε hε
  filter_upwards [((hs.union hl).union (center_rare ht)) ε hε,
    (step_grows hd).eventually (eventually_ge_atTop 8),
    (step_grows hd).eventually (sqrt_error hσ)] with k hk hk' he
  filter_upwards [hk] with n hn
  refine le_trans (rows_le n k ?_) hn
  intro i hi p hp hbad
  by_contra! h
  exact hbad (price_bounds_of_small_risk hσ hσ' hd hd' hk' he
    (by rw [(mem_pair.mp hp).1]; exact mem_starts.mp hi) h.1.1 h.1.2 h.2)

/-- Existence of the full system of price estimates (10)–(12). -/
theorem prices_exist : Nonempty Prices := by
  obtain ⟨σ,hσ,hσ',hg⟩ := slack_exists
  have hb : 0 < σ/16 := by positivity
  obtain ⟨d,hd,hd',hok⟩ := choose_scale hb (by linarith)
  refine ⟨⟨shorter d, longer d, d/4, tol (σ/16) d, by positivity, by linarith,
    by unfold tol; positivity, hok.mono fun _ h ↦ h.gap, ?_⟩⟩
  intro ε hε
  filter_upwards [price_bounds_rare hσ hσ' hg hd hd' ε hε, hok] with k hk hs
  filter_upwards [hk] with n hn
  exact le_trans (rows_le n k fun i _ p _ h hp ↦ h (PriceBounds.priced hp hs)) hn

/-- The entire lower-bound argument of Sections 2–5. Its sole remaining
hypothesis is the near-optimal cut estimate (1). -/
theorem linearLower_of_cut (hc : CutEstimate) : LinearLower :=
  linearLower_of_prices_cut prices_exist.some hc

end Waterman
