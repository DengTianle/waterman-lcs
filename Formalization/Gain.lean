module

public import Formalization.Channel

/-!
# Expected gain and repetition of couplings

Equation (28) is first obtained at arbitrarily large common second
lengths N. The cost of the independent repetitions is subadditive, and
the score is superadditive.
-/

@[expose] public section
noncomputable section
open Filter Real
namespace Waterman

variable {α : Type} {ρ ε δ s : ℝ} {m n a b : ℕ} {P Q : Law Input}

def MeanCoupling (ε δ : ℝ) (m n : ℕ) : Prop :=
  ∃ C : Law Input, Couples C (U m) (U n) ∧ C.info ≤ ε*δ*n ∧ G m n + δ*n ≤ C.E score

theorem mean_coupling (hr : 0 < ρ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ N : ℕ, ∃ n ≥ N, ∀ m : ℕ, Band ρ m n → MeanCoupling ε δ m n := by
  obtain ⟨β,hβ,hg⟩ := pooled_gain hr
  obtain ⟨B,⟨h₁,h₂⟩,hB⟩ := ((hg.and (FreshY.exists_of_pos hβ)).and (eventually_gt_atTop 0)).exists
  obtain ⟨S,hp,he⟩ := Scheme.exists_scheme hr hB (by positivity : 0 < ε*β/2)
    (by positivity : 0 < β^2/6)
  have hδ := mul_pos hβ S.dpos
  refine ⟨β*S.d,hδ,?_⟩
  intro N
  obtain ⟨K,hK⟩ := eventually_atTop.mp ((shape_approx 2 hδ).and
    (he.info hr (by positivity : 0 < ε*β/2)))
  let q := K+N+1
  have hq : 0 < q := Nat.succ_pos _
  have hn := Nat.le_mul_of_pos_left q (Nat.mul_pos hB S.pos)
  rw [Nat.mul_assoc] at hn
  obtain ⟨hG,hI⟩ := hK (B*(S.l*q)) (by omega)
  refine ⟨B*(S.l*q),by omega,?_⟩
  intro m hm
  have hq' := Nat.mul_pos S.pos hq
  obtain ⟨k,hk⟩ := h₂ _ _ hq' (hm.upper hr)
  obtain ⟨C,hC,hc,hg'⟩ := S.restored_gain hβ hq (hm.upper hr) hk (h₁ _ _ hq' hm) hp
  refine ⟨C,hC,hc.trans ?_,?_⟩
  · exact (hI q m hq (Nat.mul_assoc ..).symm hm).trans_eq (by ring)
  · linarith only [hG _ (hm.upper hr) (B*(S.l*q)) (by omega),hg']

theorem cat_pair (m n a b : ℕ) :
    catLaw (pair m n) (pair a b) = pair (m+a) (n+b) := by
  ext f
  simp only [E_catLaw,concat,E_pair]
  rw [E_append]
  apply Law.E_congr
  intro x _
  rw [Law.comm]
  exact Law.E_congr _ fun z _ ↦ (E_append n b (fun y ↦ f (x ++ z,y))).symm

theorem Couples.cat (h : Couples P (U m) (U n)) (g : Couples Q (U a) (U b)) :
    Couples (catLaw P Q) (U (m+a)) (U (n+b)) := by
  constructor <;> ext f <;> rw [Law.E_map,E_catLaw,E_append]
  · refine Eq.trans ?_ (h.E_fst (fun x ↦ (U a).E (fun y ↦ f (x ++ y))))
    exact P.E_congr fun p _ ↦ g.E_fst (fun y ↦ f (p.1 ++ y))
  · refine Eq.trans ?_ (h.E_snd (fun x ↦ (U b).E (fun y ↦ f (x ++ y))))
    exact P.E_congr fun p _ ↦ g.E_snd (fun y ↦ f (p.2 ++ y))

theorem Couples.info_cat (h : Couples P (U m) (U n)) (g : Couples Q (U a) (U b)) :
    (catLaw P Q).info ≤ P.info + Q.info := by
  have hx : (P.prod Q).AC ((pair m n).prod (pair a b)) :=
    (Budget.prod (show Budget P (pair m n) P.info from ⟨h.ac,h.KL.le⟩)
      (show Budget Q (pair a b) Q.info from ⟨g.ac,g.KL.le⟩)).ac
  have ht := hx.KL_map_le (fun p ↦ concat p.1 p.2)
  change (catLaw P Q).KL (catLaw (pair m n) (pair a b)) ≤ _ at ht
  rw [cat_pair] at ht
  rw [← (h.cat g).KL]
  refine ht.trans_eq ?_
  exact (h.ac.KL_prod g.ac).trans (congrArg₂ (· + ·) h.KL g.KL)

theorem Couples.repeated (h : Couples P (U m) (U n)) (r : ℕ) :
    Couples (copies P r) (U (r*m)) (U (r*n)) := by
  induction r with
  | zero => constructor <;> ext <;> simp [copies]
  | succ r ih => rw [copies,Nat.succ_mul,Nat.succ_mul]; exact ih.cat h

theorem Couples.info_repeated (h : Couples P (U m) (U n)) (r : ℕ) :
    (copies P r).info ≤ r*P.info := by
  induction r with
  | zero =>
    simp [copies,Law.info,Law.H,Law.mass,Law.P]
  | succ r ih =>
    rw [copies,Nat.cast_succ,add_mul,one_mul]
    exact ((h.repeated r).info_cat h).trans (add_le_add_left ih _)

theorem info_pair (m n : ℕ) : (pair m n).info = 0 := by
  simp [Law.info,pair,Law.H_prod]

/-- A bounded variable is subgaussian, by symmetrizing with an independent copy. -/
theorem subG_range (μ : Law α) (f : α → ℝ) {b : ℝ}
    (h : ∀ x ∈ μ.supp, ∀ y ∈ μ.supp, f x - f y ≤ b) : SubG μ f (4*b^2) := by
  intro s
  have he (x : α) : exp (s*(f x-μ.E f)) ≤ μ.E (fun y ↦ exp (s*(f x-f y))) := by
    have ht := μ.exp_E_le (fun y ↦ s*(f x-f y))
    rwa [Law.mul_E,Law.E_sub,Law.E_const] at ht
  refine (μ.E_mono he).trans ?_
  let F := fun x y ↦ exp (s*(f x-f y))
  have hs : μ.E (fun x ↦ μ.E (F x)) = μ.E (fun x ↦ μ.E fun y ↦ cosh (s*(f x-f y))) := by
    simp only [cosh_eq,← mul_neg,neg_sub,Law.E_div,Law.E_add]
    have hg := μ.comm μ F
    unfold F at *
    linarith only [hg]
  rw [hs]
  apply μ.E_le_const
  intro x hx
  apply μ.E_le_const
  intro y hy
  apply (cosh_le_exp_half_sq _).trans
  apply exp_le_exp.mpr
  have hh : |f x-f y| ≤ b := abs_sub_le_iff.mpr ⟨h x hx y hy,h y hy x hx⟩
  have hv := sq_le_sq.mpr (hh.trans (le_abs_self b))
  linarith only [mul_le_mul_of_nonneg_left hv (sq_nonneg s)]

theorem Couples.mgf (h : Couples P (U m) (U n)) (r : ℕ) (hs : 0 ≤ s) :
    (copies P r).E (fun p ↦ exp (s*(r*P.E score-score p))) ≤
      exp (r*(s^2*n^2/2)) := by
  have hg : SubG P score (4*(n:ℝ)^2) := by
    apply subG_range
    intro p hp z _
    have he := L_le_right p.1 p.2
    rw [mem_U.mp (h.right hp)] at he
    exact (sub_le_self _ (L_nonneg z.1 z.2)).trans he
  have ht : P.E (fun p ↦ exp (s*(P.E score-score p))) ≤ exp (s^2*n^2/2) := by
    have hv := hg.neg s
    rw [Law.E_neg,show s^2*(4*(n:ℝ)^2)/8 = s^2*n^2/2 by ring] at hv
    simpa only [neg_sub_neg] using hv
  induction r with
  | zero => simp [copies,score]
  | succ r ih =>
    rw [copies,E_catLaw,Nat.cast_succ,add_mul _ 1,one_mul]
    refine le_trans (b := (copies P r).E (fun p ↦ P.E fun z ↦
      exp (s*(r*P.E score-score p))*exp (s*(P.E score-score z)))) ?_ ?_
    · apply Law.E_mono
      intro p
      apply Law.E_mono
      intro z
      rw [← exp_add,exp_le_exp]
      have he : score p + score z ≤ score (concat p z) := L_append ..
      linarith only [mul_le_mul_of_nonneg_left he hs]
    · simp only [Law.mul_E,Law.E_mul]
      rw [add_mul,one_mul,exp_add]
      exact mul_le_mul ih ht (P.E_nonneg fun _ ↦ (exp_pos _).le) (exp_pos _).le

end Waterman
