module

public import Formalization.Refresh

/-!
# Applying (26) to the nested selection
-/

@[expose] public section
noncomputable section
open Real List
namespace Waterman

variable {m n B q : ℕ} {ε : ℝ}

theorem count_mask (ns : List ℕ) (z : Word) :
    ((mask ns z).count true:ℝ) = weighted (ns.map Nat.cast) z := by
  induction ns generalizing z with
  | nil => simp [mask,weighted]
  | cons a ns ih =>
    cases z with
    | nil => simp [mask,weighted]
    | cons c z =>
      rw [mask_cons,count_append,Nat.cast_add,ih]
      cases c <;> simp [weighted,count_eq_zero]

namespace Scheme

variable (S : Scheme)

/-- Joint law of the mask and the original first word. -/
def masked (B m q : ℕ) :=
  (pair m (B*(S.l*q))).bind fun p ↦
    (S.masks (splitSizes B (S.l*q) p) q).map (fun z ↦ (z,p.1))

def stirred (B m q : ℕ) := (S.masked B m q).bind (fun p ↦ refresh p.1 p.2)

theorem E_stirred (B m q : ℕ) (f : Word → ℝ) :
    (S.stirred B m q).E f = (pair m (B*(S.l*q))).E fun p ↦
      (S.draw q).E fun z ↦ (refresh (mask (splitSizes B (S.l*q) p) z) p.1).E f := rfl

theorem masked_snd (B m q : ℕ) : (S.masked B m q).map Prod.snd = U m := by
  ext f
  simp [masked,E_pair]

theorem masked_len (hq : 0 < q) (B m : ℕ) :
    ∀ p ∈ (S.masked B m q).supp, p.1.length = m := by
  intro p hp
  obtain ⟨w,hw,hp⟩ := (Law.mem_bind _).mp hp
  obtain ⟨z,hz,rfl⟩ := (Law.mem_map _).mp hp
  obtain ⟨hx,hy⟩ := mem_pair.mp hw
  obtain ⟨hl,hs⟩ := splitSizes_spec (Nat.mul_pos S.pos hq) hy
  exact (S.count_masks hl z hz).trans (hs.trans hx)

theorem masked_count (hq : 0 < q) (B m : ℕ) :
    (S.masked B m q).E (fun p ↦ (p.1.count true:ℝ)) = S.d*m := by
  rw [masked,Law.E_bind,← (pair m (B*(S.l*q))).E_const (S.d*m)]
  apply Law.E_congr
  intro p hp
  obtain ⟨hx,hy⟩ := mem_pair.mp hp
  obtain ⟨hl,hs⟩ := splitSizes_spec (Nat.mul_pos S.pos hq) hy
  simp only [masks,Law.E_map,count_mask]
  rw [S.density_draw _ _ (by rw [length_map,hl]),← Nat.cast_list_sum,hs,hx]

theorem masked_info {ω : ℝ} (h : S.Private B ω) (hq : 0 < q) (m : ℕ) :
    (S.masked B m q).info ≤ ω*S.d*(↑(B*(S.l*q)) + m:ℝ) := by
  let Q := (pair m (B*(S.l*q))).joint (fun p ↦ S.masks (splitSizes B (S.l*q) p) q)
  let T := Q.map (fun p ↦ (p.1.1,p.2))
  have he : S.masked B m q = T.map Prod.swap := by ext; rfl
  rw [he,Law.info_swap]
  have hi := h.info hq m
  rw [Nat.mul_assoc B S.l q] at hi
  exact (Q.info_map_fst Prod.fst).trans hi

theorem restore (hε : 0 < ε) (h : S.Private B (ε^2/6)) (hq : 0 < q)
    (hm : m ≤ 2*(B*(S.l*q))) :
    ∃ k : Word → Law Word, (S.stirred B m q).bind k = U m ∧
      (S.stirred B m q).E (fun x ↦ (k x).E (ham x)) ≤ ε*S.d*(↑(B*(S.l*q)):ℝ) := by
  obtain ⟨k,hk,he⟩ := (transport_random_mask _ (S.masked_snd B m q)
    (S.masked_len hq B m) ε).swap.kernel
  refine ⟨k,hk,le_of_mul_le_mul_left (he.trans ?_) hε⟩
  rw [S.masked_count hq]
  have hu : (m:ℝ) ≤ 2*(↑(B*(S.l*q)):ℝ) := by exact_mod_cast hm
  have hh := mul_le_mul_of_nonneg_left hu (mul_nonneg (sq_nonneg ε) S.dpos.le)
  linarith only [S.masked_info h hq m,hh,
    mul_nonneg (mul_nonneg (sq_nonneg ε) S.dpos.le) (Nat.cast_nonneg (α := ℝ) (B*(S.l*q)))]

end Scheme
end Waterman
