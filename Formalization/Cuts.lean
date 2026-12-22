module

public import Formalization.Covariance

/-!
# Cuts and window resampling

A cut is represented by the numbers of letters already consumed. We bound the
probability that *any* nearly optimal cut sees a rare word on its right. The
bound charges the number of nearly optimal cuts, not the length of the word.
-/

@[expose] public section
noncomputable section
open Finset Classical
namespace Waterman

abbrev Input := Word × Word

def through (p : Input) (i j : ℕ) :=
  L (p.1.take i) (p.2.take j) + L (p.1.drop i) (p.2.drop j)

def deficit (p : Input) (i j : ℕ) := L p.1 p.2 - through p i j

def cuts (p : Input) (i : ℕ) (u : ℝ) :=
  (range (p.2.length + 1)).filter fun j ↦ deficit p i j ≤ u

def N (p : Input) (i : ℕ) (u : ℝ) := ((cuts p i u).card : ℝ)

variable {p : Input} {a b v w x y : Word} {i j k m n t : ℕ} {u r : ℝ}

theorem deficit_nonneg (p : Input) (i j : ℕ) : 0 ≤ deficit p i j := by
  apply sub_nonneg.mpr
  simpa only [through, List.take_append_drop] using
    L_append (p.1.take i) (p.1.drop i) (p.2.take j) (p.2.drop j)

@[simp] theorem mem_cuts : j ∈ cuts p i u ↔ j ≤ p.2.length ∧ deficit p i j ≤ u := by
  simp [cuts, Nat.lt_succ_iff]

theorem N_sum (p : Input) (i : ℕ) (u : ℝ) :
    N p i u = ∑ j ∈ range (p.2.length + 1), ind (deficit p i j ≤ u) := by
  simp only [N, cuts, ind, sum_boole]

theorem through_swap (p : Input) (i j : ℕ) :
    through p i j = through p.swap j i := by
  simp only [through, Prod.fst_swap, Prod.snd_swap, L_comm]

theorem through_append (a b v w : Word) :
    through (a ++ b, v ++ w) a.length v.length = L a v + L b w := by
  simp [through]

theorem exists_best_cut (x y : Word) (i : ℕ) :
    ∃ j ≤ y.length, deficit (x,y) i j = 0 := by
  obtain ⟨v, w, rfl, h⟩ := L_split (x.take i) (x.drop i) y
  exact ⟨v.length, by simp, by simpa [deficit, through, sub_eq_zero] using h⟩

/-- Splitting inside a changed block charges its two parts separately. -/
theorem split_replace (a v w b x y : Word) (i : ℕ) (h : v.length = w.length) :
    L ((a ++ v ++ b).take i) x + L ((a ++ v ++ b).drop i) y ≤
    L ((a ++ w ++ b).take i) x + L ((a ++ w ++ b).drop i) y + v.length := by
  simp only [List.take_append, List.drop_append, List.length_append]
  have h₁ := L_replace (a.take i) (v.take (i-a.length)) (w.take (i-a.length))
    (b.take (i-(a.length+v.length))) x
  have h₂ := L_replace (a.drop i) (v.drop (i-a.length)) (w.drop (i-a.length))
    (b.drop (i-(a.length+v.length))) y
  have he : ((v.take (i-a.length)).length : ℝ) + (v.drop (i-a.length)).length = v.length := by
    exact_mod_cast (by simp; omega : (v.take (i-a.length)).length + (v.drop (i-a.length)).length =
      v.length)
  rw [← h]
  linarith only [h₁, h₂, he]

theorem deficit_replace (x a v w b : Word) (i j : ℕ) (h : v.length = w.length) :
    deficit (x, a ++ w ++ b) i j ≤ deficit (x, a ++ v ++ b) i j + 2 * v.length := by
  rw [deficit, deficit, through_swap, through_swap (x,a ++ v ++ b)]
  simp only [through, Prod.fst_swap, Prod.snd_swap]
  rw [L_comm x (a ++ w ++ b), L_comm x (a ++ v ++ b)]
  have h₁ := L_replace a w v b x
  have h₂ := split_replace a v w b (x.take i) (x.drop i) j h
  rw [← h] at h₁
  linarith

theorem N_replace (x a v w b : Word) (i : ℕ) (u : ℝ) (h : v.length = w.length)
    {e : ℝ} (he : 2 * (v.length:ℝ) ≤ e) :
    N (x, a ++ w ++ b) i u ≤ N (x, a ++ v ++ b) i (u+e) := by
  apply Nat.cast_le.mpr
  apply card_le_card
  intro j hj
  rw [mem_cuts] at hj ⊢
  refine ⟨by simpa [h] using hj.1, ?_⟩
  have z := deficit_replace x a w v b i j h.symm
  rw [← h] at z
  exact z.trans (add_le_add hj.2 he)

/-- A probability inequality for resampling a window. The implication must
hold for every replacement, so the test on the old block factors out. -/
theorem resample_event (h : j+k ≤ n) (bad : Word → Prop)
    (A B : Word → Prop)
    (imp : ∀ a v w b : Word, a.length = j → v.length = k → w.length = k →
      b.length = n-(j+k) → A (a ++ v ++ b) → bad v ∧ B (a ++ w ++ b)) :
    (U n).P A ≤ (U k).P bad * (U n).P B := by
  unfold Law.P
  rw [E_split_three h, E_split_three h, ← Law.mul_E]
  apply Law.E_le
  intro a ha
  rw [Law.comm, (U k).comm (U (n-(j+k))) (fun w b ↦ ind (B (a ++ w ++ b))), ← Law.mul_E]
  apply Law.E_le
  intro b hb
  rw [← Law.E_mul]
  apply Law.E_le
  intro v hv
  rw [← Law.mul_E]
  apply Law.const_le_E
  intro w hw
  rw [← ind_and]
  exact ind_mono (imp a v w b (mem_U.mp ha) (mem_U.mp hv) (mem_U.mp hw) (mem_U.mp hb))

/-- The strong form allows a test that also depends on the prescribed cut. -/
theorem resample_cut (x : Word) (i : ℕ) (hj : j ≤ n) (t : ℕ) (r : ℝ) (bad : Word → Prop) :
    (U n).P (fun y ↦ bad (win y j (2*t)) ∧ deficit (x,y) i j ≤ 2*t ∧ N (x,y) i (10*t) < r)
    ≤ (U (min (2*t) (n-j))).P bad *
      (U n).P (fun y ↦ deficit (x,y) i j ≤ 6*t ∧ N (x,y) i (6*t) < r) := by
  apply resample_event (n := n) (j := j) (k := min (2*t) (n-j)) (by omega)
  intro a v w b ha hv hw hb h
  have hvw := hv.trans hw.symm
  have he : (v.length : ℝ) ≤ 2*t := by
    exact_mod_cast (show v.length ≤ 2*t by omega)
  have eq : win (a ++ v ++ b) j (2*t) = v := by
    rw [win, List.append_assoc, ← ha, List.drop_left]
    by_cases hfit : 2*t ≤ n-j
    · rw [min_eq_left hfit] at hv
      rw [← hv, List.take_left]
    · have hz : b = [] := List.length_eq_zero_iff.mp (by omega)
      rw [hz, List.append_nil, List.take_of_length_le (by omega)]
  refine ⟨eq ▸ h.1, ?_, ?_⟩
  · linarith only [h.2.1, he, deficit_replace x a v w b i j hvw]
  · have g := N_replace x a v w b i (6*t) hvw (e := 4*t) (by linarith)
    rw [show (6:ℝ)*t + 4*t = 10*t by ring] at g
    exact g.trans_lt h.2.2

theorem count_restricted (μ : Law Word) (x : Word) (i n : ℕ) (u r : ℝ) (hr : 0 ≤ r)
    (hm : ∀ y ∈ μ.supp, y.length = n) :
    ∑ j ∈ range (n+1), μ.P (fun y ↦ deficit (x,y) i j ≤ u ∧ N (x,y) i u < r) ≤ r := by
  unfold Law.P
  rw [← Law.E_sum]
  apply Law.E_le_const
  intro y hy
  by_cases e : N (x,y) i u < r
  · rw [N_sum] at e
    change ∑ j ∈ range (y.length+1), _ < r at e
    rw [hm y hy] at e
    have he : N (x,y) i u < r := by rw [N_sum]; simpa [hm y hy] using e
    simpa only [he, and_true] using e.le
  · simpa [e] using hr

/-- Event in the first line of the resampling estimate in Section 5. -/
def exceptional (bad : Word → Prop) (t : ℕ) (r : ℝ) (i : ℕ) (p : Input) :=
  (∃ j ≤ p.2.length, bad (win p.2 j (2*t)) ∧ deficit p i j ≤ 2*t) ∧ N p i (10*t) < r

theorem resampling_bound (m n i t : ℕ) {r δ : ℝ} (hr : 0 ≤ r) (hδ : 0 ≤ δ)
    (bad : Word → Prop) (hb : ∀ k ≤ 2*t, (U k).P bad ≤ δ) :
    (pair m n).P (exceptional bad t r i) ≤ δ*r := by
  unfold Law.P
  rw [E_pair]
  apply Law.E_le_const
  intro x _
  let q := fun j (y : Word) ↦ bad (win y j (2*t)) ∧ deficit (x,y) i j ≤ 2*t ∧ N (x,y) i (10*t) < r
  refine ((U n).union_bound (p := fun y ↦ exceptional bad t r i (x,y)) (range (n+1)) q ?_).trans ?_
  · rintro y hy ⟨⟨j,hj,hbad,hd⟩,hn⟩
    exact ⟨j, mem_range.mpr (by simpa only [Nat.lt_succ_iff, ← mem_U.mp hy] using hj), hbad, hd, hn⟩
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (count_restricted (U n) x i n (6*t) r hr (fun _ h ↦ mem_U.mp h)) hδ)
    rw [mul_sum]
    refine sum_le_sum fun j hj ↦ (resample_cut x i (Nat.lt_succ_iff.mp (mem_range.mp hj)) t r bad).trans ?_
    exact mul_le_mul_of_nonneg_right (hb _ (min_le_left _ _)) (Law.P_nonneg _ _)

end Waterman
