module

public import Formalization.Tolls
public import Formalization.Reduction

/-!
# Discarding atypically long stretches in either word

A Y cut is charged at its largest offending length. The visit bound at
that length already covers every smaller stopping scale attached to the
same cut. All probability estimates are for deterministic coordinates.
-/

@[expose] public section
noncomputable section
open Real Filter Finset Classical
namespace Waterman

variable {p : Input} {B m n i j s h k : ℕ} {u : ℝ} {S : Finset ℕ}

def markedRows (n k : ℕ) (A : ℕ → Input → Prop) (p : Input) :=
  (starts n k).filter (fun i ↦ A i p)

@[simp] theorem mem_marked {A : ℕ → Input → Prop} :
    i ∈ markedRows n k A p ↔ i+k ≤ n ∧ A i p := by simp [markedRows]

theorem rows_eq (n k : ℕ) (A : ℕ → Input → Prop) :
    rows n k A = (pair n n).E (fun p ↦ ((markedRows n k A p).card:ℝ)) := by
  unfold rows Law.P
  rw [← Law.E_sum]
  apply Law.E_congr
  intro p _
  simp only [ind,sum_boole,markedRows]

theorem indicator_sum {α : Type} (A : Finset α) (E : α → Prop) {P : Prop}
    (h : P → ∃ x ∈ A, E x) : ind P ≤ ∑ x ∈ A, ind (E x) := by
  by_cases hp : P
  · obtain ⟨x,hx,he⟩ := h hp
    exact (ind_mono fun _ ↦ he).trans (single_le_sum
      (f := fun x ↦ ind (E x)) (fun _ _ ↦ ind_nonneg _) hx)
  · rw [ind_of_false hp]
    exact sum_nonneg fun _ _ ↦ ind_nonneg _

theorem card_ind {α : Type} (S : Finset α) (P : α → Prop) :
    (↑(S.filter P).card:ℝ) = ∑ x ∈ S, ind (P x) := by simp only [ind,sum_boole]

def spoiled (B m : ℕ) (u : ℝ) (i : ℕ) (p : Input) :=
  Inside p i u ∧ Ordinary p.1 i B ∧
    ∃ s ≥ B, Stop p u m s i ∧ ∃ j ∈ cuts p i u, ¬Ordinary p.2 j s

def chargeCut (m h : ℕ) (u : ℝ) (j i : ℕ) (p : Input) :=
  BadAt p.2 j h ∧ Ordinary p.2 j (h+1) ∧ Inside p i u ∧ Ordinary p.1 i (h+1) ∧
    j ∈ cuts p i u ∧ ¬Packed (cuts p i u) (m+1) (64*h)

theorem spoiled_charge (h : spoiled B m u i p) (hn : p.2.length = n) :
    ∃ j ∈ range (n+1), ∃ d ∈ Ico B (n+1), chargeCut m d u j i p := by
  obtain ⟨hi,hx,s,hs,ht,j,hj,he⟩ := h
  have hj' := (mem_cuts.mp hj).1
  unfold Ordinary at he
  push Not at he
  obtain ⟨v,hv,hv'⟩ := he
  have hvn := (bad_length hv').trans_eq hn
  let d := Nat.findGreatest (BadAt p.2 j) n
  have hd : v ≤ d := Nat.le_findGreatest hvn hv'
  have hd' : d ≤ n := Nat.findGreatest_le _
  refine ⟨j,mem_range.mpr (by omega),d,mem_Ico.mpr (by omega),
    Nat.findGreatest_spec hvn hv',?_,hi,hx.mono (by omega),hj,?_⟩
  · intro l hl hb
    exact Nat.findGreatest_is_greatest hl ((bad_length hb).trans_eq hn) hb
  · rintro ⟨W,hW,hw,hsep⟩
    exact ht.2 ⟨W,hW,hw,fun a ha b hb he ↦ le_trans (by omega) (hsep a ha b hb he)⟩

theorem chargeCut_bound (hh : 0 < h) (m n j : ℕ) (u : ℝ) (p : Input) :
    ∑ i ∈ range (n+1), ind (chargeCut m h u j i p) ≤
      visitCap (m+1) (64*h) (h+1)*ind (BadAt p.2 j h) := by
  rw [← card_ind]
  let S := (range (n+1)).filter (fun i ↦ chargeCut m h u j i p)
  change (S.card:ℝ) ≤ _
  rcases S.eq_empty_or_nonempty with e|⟨i,hi⟩
  · rw [e,card_empty,Nat.cast_zero]
    exact mul_nonneg (by positivity) (ind_nonneg _)
  have hb := (mem_filter.mp hi).2
  rw [ind_of_true hb.1,mul_one]
  exact Nat.cast_le.mpr (visit_bound (by positivity) hb.2.1 fun i h' ↦ (mem_filter.mp h').2.2.2)

def switchBudget (m h : ℕ) :=
  (1 + (visitCap (m+1) (64*h) (h+1):ℝ)) * (2*exp (-(1/128*h)))

def irregular (B m : ℕ) (u : ℝ) (i : ℕ) (p : Input) :=
  ¬Ordinary p.1 i B ∨ spoiled B m u i p

theorem irregular_count_bound (hB : 4 ≤ B) (hp : p ∈ (pair n n).supp) (m : ℕ) (u : ℝ) :
    (↑(markedRows n 0 (irregular B m u) p).card:ℝ) ≤
    ∑ j ∈ range (n+1), ∑ h ∈ Ico B (n+1),
      (ind (BadAt p.1 j h) + visitCap (m+1) (64*h) (h+1)*ind (BadAt p.2 j h)) := by
  obtain ⟨hx,hy⟩ := mem_pair.mp hp
  rw [markedRows,starts,Nat.sub_zero,card_ind]
  simp only [sum_add_distrib]
  rw [← sum_add_distrib]
  have hv (i : ℕ) : ind (irregular B m u i p) ≤
      (∑ h ∈ Ico B (n+1), ind (BadAt p.1 i h)) +
      ∑ j ∈ range (n+1), ∑ h ∈ Ico B (n+1), ind (chargeCut m h u j i p) := by
    have h₀ : 0 ≤ ∑ h ∈ Ico B (n+1), ind (BadAt p.1 i h) :=
      sum_nonneg fun _ _ ↦ ind_nonneg _
    have h₁ : 0 ≤ ∑ j ∈ range (n+1), ∑ h ∈ Ico B (n+1), ind (chargeCut m h u j i p) :=
      sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ ind_nonneg _
    by_cases e : irregular B m u i p
    · rcases e with h|h
      · apply le_add_of_le_of_nonneg _ h₁
        apply indicator_sum
        intro _
        unfold Ordinary at h
        push Not at h
        obtain ⟨d,hd,hv⟩ := h
        exact ⟨d,mem_Ico.mpr ⟨hd,Nat.lt_succ_of_le ((bad_length hv).trans_eq hx)⟩,hv⟩
      · apply le_add_of_nonneg_of_le h₀
        obtain ⟨j,hj,d,hd,he⟩ := spoiled_charge h hy
        refine le_trans ?_ (single_le_sum (fun _ _ ↦ sum_nonneg fun _ _ ↦ ind_nonneg _) hj)
        exact indicator_sum _ _ (fun _ ↦ ⟨d,hd,he⟩)
    · rw [ind_of_false e]
      exact add_nonneg h₀ h₁
  refine (sum_le_sum fun i _ ↦ hv i).trans ?_
  rw [sum_add_distrib,sum_add_distrib]
  apply add_le_add_right
  rw [sum_comm]
  apply sum_le_sum
  intro j _
  rw [sum_comm]
  exact sum_le_sum fun h hh ↦ chargeCut_bound (h := h) (by have := (mem_Ico.mp hh).1; omega) .. 

theorem irregular_rows (hB : 4 ≤ B) (m n : ℕ) (u : ℝ) :
    rows n 0 (irregular B m u) ≤ (↑(n+1):ℝ)*∑ h ∈ Ico B (n+1), switchBudget m h := by
  rw [rows_eq]
  refine le_trans ((pair n n).E_le fun _ hp ↦ irregular_count_bound hB hp m u) ?_
  rw [← nsmul_eq_mul,← card_range (n+1),← sum_const]
  simp only [Law.E_sum,card_range]
  apply sum_le_sum
  intro j _
  apply sum_le_sum
  intro h hh
  have he := bad_prob n j (hB.trans (mem_Ico.mp hh).1)
  simp only [Law.E_add,Law.mul_E,E_pair,Law.E_const]
  unfold switchBudget
  rw [add_mul,one_mul]
  exact add_le_add he (mul_le_mul_of_nonneg_left he (by positivity))

theorem switches_rare :
    ∀ᶠ m : ℕ in atTop, ∀ n (u : ℝ),
      rows n 0 (irregular (m^4) m u) ≤ (↑(n+1):ℝ)*(1/((↑(m^4):ℝ)+1)) := by
  filter_upwards [eventually_scale (eventually_rate (by norm_num : (0:ℝ) < 1/128)),
    eventually_rate_toll 10000 (by norm_num) 1,eventually_ge_atTop 4] with m he ht hm n u
  have hb := hm.trans (Nat.le_self_pow (by decide : 4 ≠ 0) m)
  refine (irregular_rows hb m n u).trans (mul_le_mul_of_nonneg_left
    (le_trans ?_ (sum_toll (m^4) (n+1))) (by positivity))
  apply sum_le_sum
  intro h hh
  have hs := (mem_Ico.mp hh).1
  refine le_trans ?_ (ht h hs)
  unfold switchBudget visitCap
  push_cast
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (he h hs)
    (by norm_num : (0:ℝ) ≤ 2)) (by positivity)).trans ?_
  have h₁ : (4:ℝ) ≤ h := by exact_mod_cast hb.trans hs
  have h₂ : (1:ℝ) ≤ 256^(m+1) := one_le_pow₀ (by norm_num)
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (rate_pos _).le
  nlinarith

end Waterman
