module

public import Formalization.Payoff

/-!
# Gluing the restorations and separating the final channel

Only the two terms in the payoff have to survive the last resampling.
They depend on the two pairwise marginals (edited X, Y) and (edited X, U).
-/

@[expose] public section
noncomputable section
open Real List
namespace Waterman

variable {B m n q : ℕ} {β ε : ℝ} {P : Law Input} {μ : Law Word} {k : Input → Law Word}

abbrev Triple := Input × Word

def reward (v : Triple) := payoff v.1 v.2

theorem scatter_len (z x y : Word) : (scatter z x y).length = z.length := by
  induction z generalizing x y with
  | nil => rfl
  | cons c z ih => cases c <;> simp [scatter,ih]

theorem apply_restoration (T : Law Triple) (ht : Couples T P μ) (hm : μ.Count m)
    (K : Word → Law Word) (hk : μ.bind K = U m)
    (he : μ.E (fun x ↦ (K x).E (ham x)) ≤ ε) :
    ∃ R : Law Triple, Couples R P (U m) ∧ T.E reward - ε ≤ R.E reward := by
  let R := T.bind (fun t ↦ (K t.2).map (t.1,·))
  refine ⟨R,⟨?_,?_⟩,?_⟩
  · ext f
    simpa [R] using ht.E_fst f
  · ext f
    exact (ht.E_snd (fun x ↦ (K x).E f)).trans (Law.E_bind_eq hk f)
  have hh := (ht.E_snd (fun x ↦ (K x).E (ham x))).trans_le he
  refine (sub_le_sub_left hh (T.E reward)).trans ?_
  rw [← Law.E_sub]
  apply T.E_le
  intro t h
  rw [← (K t.2).E_const (reward t),← Law.E_sub]
  apply Law.E_le
  intro x hx
  have hu : x ∈ (U m).supp := by
    rw [← hk]
    exact (Law.mem_bind _).mpr ⟨_,ht.right h,hx⟩
  exact payoff_ham t.1 ((hm _ (ht.right h)).trans (mem_U.mp hu).symm)

theorem separate (R : Law Triple) (hr : Couples R P (U m)) (hn : P.map Prod.snd = U n) :
    ∃ C : Law Input, Couples C (U m) (U n) ∧ C.info ≤ P.info ∧ R.E reward ≤ C.E score := by
  let Q := R.map fun t ↦ (t.1.1,t.2)
  have hf : Q.map Prod.fst = P.map Prod.fst := by
    ext f
    exact hr.E_fst (fun p ↦ f p.1)
  have hs : Q.map Prod.snd = U m := hr.snd
  let C := P.bind fun p ↦ (Q.kernel p.1).map (fun z ↦ (z,p.2))
  refine ⟨C,⟨?_,?_⟩,P.info_channel Q.kernel,?_⟩
  · have e := Q.bind_kernel
    rw [hf,hs] at e
    ext f
    exact Law.E_bind_eq e f
  · ext f
    simpa [C] using Law.E_map_eq hn f
  have he : R.E reward = P.E (fun p ↦ (Q.kernel p.1).E (payoff p)) := by
    have hL : R.E (fun t ↦ L t.1.1 t.2) = P.E (fun p ↦ (Q.kernel p.1).E (L p.1)) := by
      have e := Q.E_kernel L
      rw [hf,Law.E_map] at e
      exact e.symm
    unfold reward payoff
    rw [Law.E_add,hr.E_fst (fun p ↦ score p - width p),hL]
    simp only [Law.E_add,Law.E_const]
  rw [he]
  exact P.E_mono fun p ↦ Law.E_mono _ fun z ↦ payoff_le p z

namespace Scheme

variable (S : Scheme)

/-- Couple the canonical edit to the intermediate word made with Y*. -/
def combined (m B q : ℕ) (k : Input → Law Word) : Law Triple :=
  (pair m (B*(S.l*q))).bind fun p ↦ (k p).bind fun y ↦ (S.draw q).bind fun z ↦
    (rebuild B (splitSizes B (S.l*q) p) z p.1 y).map (output B (S.l*q) p z,·)

theorem combined_laws (hq : 0 < q) (h : FreshY m B (S.l*q) k ε) :
    Couples (S.combined m B q k) (S.result B m q) (S.stirred B m q) := by
  constructor
  · ext f
    simp only [combined,result,Law.E_bind,Law.E_map,Law.E_const,Nat.mul_assoc]
  · rw [← interim_eq S hq h]
    ext; rfl

theorem result_snd (hq : 0 < q) (B m : ℕ) :
    (S.result B m q).map Prod.snd = U (B*(S.l*q)) := by
  ext f
  rw [Law.E_map,result,Nat.mul_assoc,Law.E_bind]
  refine Eq.trans ?_ (Law.E_map_eq (Law.snd_prod (U m) (U (B*(S.l*q)))) f)
  apply Law.E_congr
  intro p hp
  rw [Law.E_map,← (S.draw q).E_const (f p.2)]
  exact Law.E_congr _ fun z hz ↦ congrArg f (output_len (Nat.mul_pos S.pos hq)
    (mem_pair.mp hp).2 (S.count_draw _ _ hz)).1

theorem stirred_len (hq : 0 < q) (B m : ℕ) : (S.stirred B m q).Count m := by
  intro x hx
  obtain ⟨p,hp,hx⟩ := (Law.mem_bind _).mp hx
  obtain ⟨v,_,rfl⟩ := (Law.mem_map _).mp hx
  exact (scatter_len ..).trans (S.masked_len hq B m _ hp)

theorem combined_payoff (hq : 0 < q) (h : FreshY m B (S.l*q) k β)
    (hg : 4*β*B ≤ (pooled m B (S.l*q)).E gain) :
    M m (B*(S.l*q)) + 3*β*S.d*(↑(B*(S.l*q)):ℝ) ≤ (S.combined m B q k).E reward := by
  let μ := pair m (B*(S.l*q))
  let f := fun p : Input ↦ ((blocks B (S.l*q) p).map gain).sum
  refine le_trans (b := μ.E fun p ↦ (k p).E fun y ↦ score p + S.d*(f p - ham p.2 y)) ?_ ?_
  · have e : (↑(S.l*q):ℝ)*(pooled m B (S.l*q)).E gain = μ.E f :=
      E_pooled (Nat.mul_pos S.pos hq) m B _
    have he : μ.E score = M m (B*(S.l*q)) := rfl
    simp only [Law.E_add,Law.E_const,Law.mul_E,Law.E_sub]
    rw [he,← e]
    have hi := mul_le_mul_of_nonneg_left hg (Nat.cast_nonneg (α := ℝ) (S.l*q))
    have hh : μ.E (fun p ↦ (k p).E (ham p.2)) ≤ β*(↑(B*(S.l*q)):ℝ) := h.cost
    rw [Nat.cast_mul B] at hh ⊢
    linarith only [mul_le_mul_of_nonneg_left hi S.dpos.le,mul_le_mul_of_nonneg_left hh S.dpos.le]
  · apply μ.E_le
    intro p hp
    apply Law.E_le
    intro y hy
    exact payoff_local S hq (mem_pair.mp hp).2 (h.length hp hy)

theorem restored_gain (hβ : 0 < β) (hq : 0 < q) (hm : m ≤ 2*(B*(S.l*q)))
    (h : FreshY m B (S.l*q) k β) (hg : 4*β*B ≤ (pooled m B (S.l*q)).E gain)
    (hp : S.Private B (β^2/6)) :
    ∃ C : Law Input, Couples C (U m) (U (B*(S.l*q))) ∧ C.info ≤ (S.result B m q).info ∧
      M m (B*(S.l*q)) + 2*β*S.d*(↑(B*(S.l*q)):ℝ) ≤ C.E score := by
  obtain ⟨K,hK,he⟩ := S.restore hβ hp hq hm
  obtain ⟨R,hR,h₁⟩ := apply_restoration _ (S.combined_laws hq h) (S.stirred_len hq B m) K hK he
  obtain ⟨C,hC,hc,h₂⟩ := separate R hR (S.result_snd hq B m)
  exact ⟨_,hC,hc,by linarith only [h₁,h₂,S.combined_payoff hq h hg]⟩

end Scheme
end Waterman
