module

public import Formalization.Mask

/-!
# Simultaneous information budgets (23)

Both scale constraints hold eventually, so we may take a multiple of the
old group size satisfying both. No lower bound on the new retention rate
is needed, only strict positivity.
-/

@[expose] public section
noncomputable section
open Filter Real List
namespace Waterman

variable {ρ ω χ : ℝ} {m n b B q : ℕ} {p : Input}

def lengths (A : Pieces) := A.map (fun p ↦ p.1.length)
def splitSizes (b q : ℕ) (p : Input) := lengths (blocks b q p)

@[simp] theorem lengths_len (A : Pieces) : (lengths A).length = A.length := by simp [lengths]
@[simp] theorem lengths_sum (A : Pieces) : (lengths A).sum = (join A).1.length := by
  simp [lengths,join,length_flatten,Function.comp_def]

theorem splitSizes_spec (hq : 0 < q) (hp : p.2.length = b*q) :
    (splitSizes b q p).length = q ∧ (splitSizes b q p).sum = p.1.length := by
  simp [splitSizes,(division_blocks hq hp).count,join_blocks hq hp]

namespace Scheme

theorem choose_levels (hr : 0 < ρ) (hB : 0 < B) (j : ℕ) (hω : 0 < ω) :
    ∃ S : Scheme, S.Private B ω ∧ S.Efficient B ρ (4*(3/4:ℝ)^j) := by
  induction j generalizing ω with
  | zero =>
    rw [pow_zero,mul_one]
    exact ⟨base,base_private B hω.le,efficient_start hr B⟩
  | succ j ih =>
    obtain ⟨S,hp,he⟩ := ih (show 0 < ω/2 by positivity)
    let C := 4*(3/4:ℝ)^j
    have h := (S.private_thin hp (show 0 < ω/2 by positivity)).and
      (S.efficient_thin he hr (show 0 < C/4 by unfold C; positivity))
    obtain ⟨N,hN⟩ := eventually_atTop.1 h
    let d := N+1
    have hd : 0 < d := Nat.succ_pos _
    have hb := Nat.mul_pos hB (Nat.mul_pos S.pos hd)
    have hn : N ≤ B*(S.l*d) := by
      exact le_trans (Nat.le_succ _) ((Nat.le_mul_of_pos_left _ S.pos).trans
        (Nat.le_mul_of_pos_left _ hB))
    obtain ⟨h₁,h₂⟩ := hN _ hn
    have h₃ := h₁ d hd rfl (thinRate _ hb)
    rw [add_halves] at h₃
    refine ⟨_,h₃,?_⟩
    rw [show 4*(3/4:ℝ)^(j+1) = 4*(3/4:ℝ)^j/2+C/4 by unfold C; ring]
    exact h₂ d hd hb rfl

theorem exists_scheme (hr : 0 < ρ) (hB : 0 < B) (hχ : 0 < χ) (hω : 0 < ω) :
    ∃ S : Scheme, S.Private B ω ∧ S.Efficient B ρ χ := by
  have ht : Tendsto (fun j : ℕ ↦ (3/4:ℝ)^j) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  obtain ⟨j,hj⟩ := ((ht.const_mul 4).eventually (gt_mem_nhds
    (show 4*0 < χ by simpa))).exists
  obtain ⟨S,hp,he⟩ := choose_levels hr hB j hω
  refine ⟨S,hp,?_⟩
  intro q m hq hm
  exact (he q m hq hm).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hj.le S.dpos.le) (by positivity))

variable {S : Scheme}

theorem Private.info (h : S.Private B ω) (hq : 0 < q) (m : ℕ) :
    ((pair m (B*S.l*q)).joint (fun p ↦ S.masks (splitSizes B (S.l*q) p) q)).info ≤
      ω*S.d*(↑(B*S.l*q) + m:ℝ) := by
  obtain ⟨R,hR⟩ := h
  have he (p : Input) (hp : p ∈ (pair m (B*S.l*q)).supp) :
      Budget (S.masks (splitSizes B (S.l*q) p) q) (R m) (ω*S.d*(↑(B*S.l*q) + m:ℝ)) := by
    obtain ⟨hx,hy⟩ := mem_pair.mp hp
    obtain ⟨hl,hs⟩ := splitSizes_spec (Nat.mul_pos S.pos hq) (hy.trans (Nat.mul_assoc ..))
    have g := hR q _ hl
    rwa [hs,hx,hl,← Nat.mul_assoc] at g
  exact (Law.info_le_KL _ _ (R m) (fun p hp ↦ (he p hp).ac)).trans
    (Law.E_le_const _ fun p hp ↦ (he p hp).le)

theorem Efficient.info (h : S.Efficient B ρ χ) (hr : 0 < ρ) (hχ : 0 < χ) :
    ∀ᶠ n : ℕ in atTop, ∀ q m : ℕ, 0 < q → n = B*S.l*q → Band ρ m n →
      (S.result B m q).info ≤ 2*χ*S.d*n := by
  let r := χ*S.d/6
  have hr' : 0 < r := by unfold r; have := S.dpos; positivity
  filter_upwards [eventually_absorb (geomCost r) (show 0 < χ*S.d/2 from
    div_pos (mul_pos hχ S.dpos) (by norm_num))] with n hn q m hq e hm
  subst n
  have he := S.result_length hq B m
  have hi := charge_info (S.result B m q) (n := B*S.l*q) hr' (fun _ hp ↦ (he _ hp).1)
  have hl : (S.result B m q).E (fun p ↦ (p.1.length:ℝ)) ≤ 3*(↑(B*S.l*q):ℝ) := by
    apply Law.E_le_const
    intro p hp
    exact_mod_cast (show p.1.length ≤ 3*(B*S.l*q) by
      have := (he _ hp).2; have := hm.upper hr; omega)
  have ht := mul_le_mul_of_nonneg_left hl hr'.le
  unfold r at *
  linarith only [ht,hi,h q m hq hm,hn]

end Scheme
end Waterman
