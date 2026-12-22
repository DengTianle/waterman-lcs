module

public import Formalization.Scheme

/-!
# Entropy accounting on whole words

The coarse output list can be reconstructed by splitting all the way to
the basic scale and then joining consecutive groups. This avoids a second
canonicity argument at the coarse scale.
-/

@[expose] public section
noncomputable section
open Real Filter List
namespace Waterman

variable {B b q m l : ℕ} {A : Pieces} {p : Input}

def regroup (l : ℕ) : ℕ → Pieces → Pieces
  | 0, _ => []
  | q+1, A => join (A.take l)::regroup l q (A.drop l)

theorem join_regroup (h : A.length = l*q) : join (regroup l q A) = join A := by
  induction q generalizing A with
  | zero => simp at h; simp [h,regroup]
  | succ q ih =>
    rw [Nat.mul_succ] at h
    rw [regroup,join_cons,ih (by simp [h]),← join_append,take_append_drop]

theorem sum_bits (A : Pieces) : (A.map bits).sum = bits (join A) := by
  induction A with
  | nil => simp [bits]
  | cons p A ih =>
    rw [map_cons,sum_cons,ih]
    simp [bits,concat]
    ring

theorem charge_list {P : Law Pieces} (hc : P.Count q) :
    charge (P.map join) = q * P.pool.E bits - (P.map join).H := by
  rw [charge,hc.E_pool,Law.E_map]
  simp only [sum_bits]

theorem join_samples (hq : 0 < q) (m b : ℕ) :
    (samples m b q).map join = pair m (b*q) := by
  rw [samples,Law.map_map]
  exact Law.map_eq_self fun _ h ↦ join_blocks hq (mem_pair.mp h).2

theorem H_samples (hq : 0 < q) (m b : ℕ) :
    (samples m b q).H = (pair m (b*q)).H :=
  Law.H_map_eq _ _ join fun _ h ↦ join_blocks hq (mem_pair.mp h).2

namespace Scheme
variable (S : Scheme)

theorem each_eq (hq : A.length = q) (hw : ∀ p ∈ A, p.2.length = B*S.l) :
    Law.each (S.channel B) A = (S.draw q).map (fun z ↦
      regroup S.l q (edit (A.map (blocks B S.l)).flatten z)) := by
  induction A generalizing q with
  | nil => subst q; ext; rfl
  | cons p A ih =>
    cases q with
    | zero => simp at hq
    | succ q =>
      have he := ih (Nat.succ.inj hq) (fun _ h ↦ hw _ (mem_cons_of_mem _ h))
      have hl := (division_blocks S.pos (hw p mem_cons_self)).count
      ext f
      rw [Law.E_each_cons,he,Law.E_map,draw,draw,E_batches_succ,channel,Law.E_map]
      apply Law.E_congr
      intro z hz
      rw [Law.E_map]
      apply Law.E_congr
      intro y _
      have h := hl.trans (S.len z hz).symm
      have hg : (edit (blocks B S.l p) z).length = S.l := by
        simp [edit,hl,S.len _ hz]
      rw [map_cons,flatten_cons,edit_append h,regroup,take_left' hg,drop_left' hg]
      rfl

def groupLaw (B m q : ℕ) := (samples m (B*S.l) q).bind (Law.each (S.channel B))

theorem group_eq (hq : 0 < q) (m B : ℕ) :
    S.groupLaw B m q = (pair m ((B*S.l)*q)).bind fun w ↦
      (S.draw q).map (fun z ↦ regroup S.l q (edit (blocks B (S.l*q) w) z)) := by
  rw [groupLaw,samples]
  ext f
  rw [Law.E_bind,Law.E_map,Law.E_bind]
  apply Law.E_congr
  intro w hw
  have hy := (mem_pair.mp hw).2
  have h := division_blocks hq hy
  rw [S.each_eq h.count (fun _ hp ↦ h.width hp),blocks_refine S.pos hq hy]

theorem join_group (hq : 0 < q) (m B : ℕ) :
    (S.groupLaw B m q).map join = S.result B m q := by
  rw [S.group_eq hq,result]
  ext f
  simp only [Law.E_map,Law.E_bind]
  apply Law.E_congr
  intro w hw
  apply Law.E_congr
  intro z hz
  have he := (division_blocks (Nat.mul_pos S.pos hq)
    ((mem_pair.mp hw).2.trans (Nat.mul_assoc ..))).count
  rw [join_regroup (by simp [edit,he,S.count_draw _ _ hz])]
  rfl

theorem recover_group (hq : 0 < q) (m B : ℕ) :
    (S.result B m q).map (fun w ↦ regroup S.l q (blocks B (S.l*q) w)) = S.groupLaw B m q := by
  rw [S.group_eq hq,result]
  ext f
  simp only [Law.E_map,Law.E_bind]
  apply Law.E_congr
  intro w hw
  apply Law.E_congr
  intro z hz
  rw [blocks_output (Nat.mul_pos S.pos hq) ((mem_pair.mp hw).2.trans (Nat.mul_assoc ..))
    (S.count_draw _ _ hz)]

theorem H_group (hq : 0 < q) (m B : ℕ) :
    (S.groupLaw B m q).H = (S.result B m q).H := by
  apply le_antisymm
  · rw [← S.recover_group hq]
    exact Law.H_map_le ..
  · rw [← S.join_group hq]
    exact Law.H_map_le ..

theorem charge_group (hq : 0 < q) (m B : ℕ) :
    charge (S.result B m q) =
      q * ((pooled m (B*S.l) q).bind (S.channel B)).E bits - (S.groupLaw B m q).H := by
  have e := count_samples hq m (B*S.l)
  have h := charge_list (e.each (S.channel B))
  rw [e.pool_each hq] at h
  change charge ((S.groupLaw B m q).map join) = _ - ((S.groupLaw B m q).map join).H at h
  rwa [S.join_group hq,← S.H_group hq] at h

theorem pooled_le_charge (hq : 0 < q) (m B : ℕ) :
    q * charge ((pooled m (B*S.l) q).bind (S.channel B)) ≤ charge (S.result B m q) := by
  have e := count_samples hq m (B*S.l)
  have h := (e.each (S.channel B)).H_pool hq
  rw [e.pool_each hq] at h
  rw [S.charge_group hq,charge,mul_sub]
  exact sub_le_sub_left h _

/-- Whole-word inequality (22). -/
theorem charge_le_pooled (hq : 0 < q) (m B : ℕ) :
    charge (S.result B m q) ≤ q * (charge ((pooled m (B*S.l) q).bind (S.channel B)) -
      charge (pooled m (B*S.l) q)) := by
  have e := count_samples hq m (B*S.l)
  have h := e.H_each hq (S.channel B)
  have hi := charge_list e
  rw [join_samples hq,charge_pair,← H_samples hq] at hi
  rw [S.charge_group hq,charge,charge]
  unfold pooled groupLaw
  linarith only [h,hi]

/-- A uniform bound per retained basic block, scaled by its width. -/
def Efficient (B : ℕ) (ρ C : ℝ) : Prop :=
  ∀ q m : ℕ, 0 < q → Band ρ m (B*S.l*q) →
    charge (S.result B m q) ≤ C*S.d*(↑(B*S.l*q):ℝ)

theorem efficient_start {ρ : ℝ} (hr : 0 < ρ) (B : ℕ) : base.Efficient B ρ 4 := by
  intro q m hq hm
  rw [charge]
  refine le_trans (sub_le_self _ (Law.H_nonneg _)) (Law.E_le_const _ ?_)
  intro p hp
  obtain ⟨hy,hx⟩ := base.result_length hq _ _ _ hp
  have he : (p.1.length:ℝ) ≤ 3*(↑(B*base.l*q):ℝ) := by
    exact_mod_cast (show p.1.length ≤ 3*(B*base.l*q) by have := hm.upper hr; omega)
  rw [bits,hy,show base.d = 1 by rfl]
  refine (mul_le_of_le_one_right (by positivity) log2_le).trans ?_
  linarith

theorem efficient_thin {ρ C ε : ℝ} (h : S.Efficient B ρ C) (hr : 0 < ρ)
    (hε : 0 < ε) :
    ∀ᶠ b : ℕ in atTop, ∀ (d : ℕ) (hd : 0 < d) (hb : 0 < b), b = B*(S.l*d) →
      (S.thin d hd (thinRate b hb)).Efficient B ρ (C/2+ε) := by
  filter_upwards [halve_local hr (mul_pos hε S.dpos)] with b hloc
  intro d hd hb he q m hq hm
  let t := thinRate b hb
  let T := S.expand d hd
  let U' := S.thin d hd t
  have eb : b = B*T.l := he
  have hm' : Band ρ m (b*q) := by rw [he]; exact hm
  have l : Local b (T.channel B) := by rw [eb]; exact T.local_channel B
  have hx := hloc hb q m hq hm' (T.channel B) l
  have hu := U'.charge_le_pooled hq m B
  have h₀ : B*U'.l = b := he.symm
  rw [h₀] at hu
  have h₁ : (pooled m b q).bind (U'.channel B) =
      (pooled m b q).bind (diluted t (T.channel B)) :=
    Law.bind_congr (fun _ hp ↦ S.channel_thin d hd t ((pooled_width hq hp).trans he))
  rw [h₁] at hu
  have hv := T.pooled_le_charge hq m B
  rw [← eb] at hv
  have hi : b*q = B*S.l*(d*q) := by rw [he]; ring
  have ho : charge (T.result B m q) ≤ C*S.d*(↑(b*q):ℝ) := by
    rw [hi,show T.result B m q = _ from S.result_expand d hd B m q]
    exact h (d*q) m (Nat.mul_pos hd hq) (hi ▸ hm')
  have hq' : (0:ℝ) ≤ q := Nat.cast_nonneg _
  have hh := hu.trans (mul_le_mul_of_nonneg_left hx hq')
  change charge (U'.result B m q) ≤ (C/2+ε)*(t.s*S.d)*(↑(B*U'.l*q):ℝ)
  rw [h₀]
  have h₂ := mul_le_mul_of_nonneg_left (hv.trans ho) t.pos.le
  push_cast at *
  unfold t at *
  linarith only [hh,h₂]

end Scheme
end Waterman
