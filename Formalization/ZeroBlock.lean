module

public import Formalization.Cuts
public import Formalization.Concentration

/-!
# Forcing a constant block

This implements the deterministic comparisons of Sections 4–5. Price bounds are
expressed after subtracting the benchmark mean in the rectangle, so the same
bounds work for near-optimal segments and for the forced path.
-/

@[expose] public section
noncomputable section
open Real Filter Finset
namespace Waterman

/-- Average after a fresh insertion of length `a` in place of `k` letters. -/
def B (p : Input) (i k a : ℕ) :=
  (U a).E fun w ↦ L (splice p.1 i k w) p.2

def zeros (t : ℕ) : Word := List.replicate t false

@[simp] theorem len_zeros (t : ℕ) : (zeros t).length = t := List.length_replicate

variable {k i j n m t a h l : ℕ} {x y v : Word} {p : Input} {ρ τ : ℝ}

/-- A row is regular for prices if replacing the tested block by a shorter
or a longer one rules out the two extreme aspect ratios. -/
structure Priced (k h l : ℕ) (ρ τ : ℝ) (i : ℕ) (p : Input) : Prop where
  low : ∀ v : ℕ, (v:ℝ) ≤ (1/2+ρ)*k →
    B p i k h + v + 4*τ*k ≤ L p.1 p.2 + M h v
  high : ∀ v : ℕ, (2-ρ)*k ≤ (v:ℝ) →
    B p i k l + k + 4*τ*k ≤ L p.1 p.2 + M l v
  center : B p i k k ≤ L p.1 p.2 + τ*k

def InteriorGap (k : ℕ) (ρ τ : ℝ) : Prop :=
  ∀ v : ℕ, (1/2+ρ)*k < (v:ℝ) → (v:ℝ) < (2-ρ)*k →
    (v:ℝ)/2 + 4*τ*k ≤ M k v

theorem keep_cuts (p : Input) (i k a : ℕ) {s v q : Word} (he : p.2 = s ++ v ++ q) :
    L (p.1.take i) s + fresh a v + L (p.1.drop (i+k)) q ≤ B p i k a := by
  refine le_trans (b := (U a).E fun w ↦ L (p.1.take i) s + L w v + L (p.1.drop (i+k)) q) ?_ ?_
  · simp only [Law.E_add, Law.E_const, fresh, le_refl]
  · apply Law.E_mono
    intro w
    rw [he]
    exact L_append_three ..

/-- This form includes a possibly suboptimal path segment. -/
def Segment (p : Input) (i k : ℕ) (u : ℝ) (v : Word) : Prop :=
  ∃ s q : Word, p.2 = s ++ v ++ q ∧
    L p.1 p.2 - u ≤ L (p.1.take i) s + L (win p.1 i k) v + L (p.1.drop (i+k)) q

theorem Segment.compare {u : ℝ} (hs : Segment p i k u v) (a : ℕ) :
    L p.1 p.2 - u - L (win p.1 i k) v + fresh a v ≤ B p i k a := by
  obtain ⟨s,q,he,h⟩ := hs
  linarith only [h, keep_cuts p i k a he]

theorem Priced.interior (hp : Priced k h l ρ τ i p)
    (ht : 0 < τ*k) {u : ℝ} (hu : u ≤ τ*k) (hs : Segment p i k u v)
    (hh : M h v.length ≤ fresh h v + τ*k) (hl : M l v.length ≤ fresh l v + τ*k) :
    (1/2+ρ)*k < (v.length:ℝ) ∧ (v.length:ℝ) < (2-ρ)*k := by
  constructor
  · by_contra! he
    linarith only [hp.low _ he, hs.compare h, hh, ht, hu, L_le_right (win p.1 i k) v]
  · by_contra! he
    have hb : ((win p.1 i k).length : ℝ) ≤ k := by simp
    linarith only [hp.high _ he, hs.compare l, hl, ht, hu, L_le_left (win p.1 i k) v, hb]

/-- Local test on a word beginning at a prescribed cut. -/
def Irregular (k h l : ℕ) (τ : ℝ) (y : Word) : Prop :=
  ∃ v ≤ y.length, ((y.take v).count false:ℝ) > (v:ℝ)/2 + τ*k ∨
    ∃ a ∈ ({h,k,l} : Finset ℕ), fresh a (y.take v) < M a v - τ*k

theorem regular_prefix (hy : ¬Irregular k h l τ y) (hv : v <+: y) :
    (v.count false:ℝ) ≤ (v.length:ℝ)/2 + τ*k ∧
    ∀ a ∈ ({h,k,l} : Finset ℕ), M a v.length ≤ fresh a v + τ*k := by
  have hf : y.take v.length = v := (List.prefix_iff_eq_take.mp hv).symm
  constructor
  · by_contra! hc
    exact hy ⟨_, hv.length_le, .inl (by rw [hf]; exact hc)⟩
  · intro a ha
    by_contra! hc
    exact hy ⟨_, hv.length_le, .inr ⟨a,ha,by rw [hf]; linarith⟩⟩

/-- The piece assigned to the zeros may be longer than the window tested. -/
theorem forced_piece (p : Input) (i k : ℕ) :
    ∃ s v q : Word, p.2 = s ++ v ++ q ∧ v.length ≤ 2*k ∧
      deficit p i s.length ≤ 2*k ∧
      ∃ z : ℝ, z ≤ k ∧ z ≤ v.length ∧
        (v.length < 2*k → z ≤ (v.count false:ℝ)) ∧
        L (splice p.1 i k (zeros k)) p.2 ≤ L (p.1.take i) s + z + L (p.1.drop (i+k)) q := by
  let a := p.1.take i
  let b := p.1.drop (i+k)
  let w := win p.1 i k
  obtain ⟨s,u,r,he,hs⟩ := L_split_three a (zeros k) b p.2
  let z := L (zeros k) u
  have hz : z ≤ k := by simpa only [len_zeros] using L_le_left (zeros k) u
  have h₁ : L p.1 p.2 ≤ L (a ++ zeros k ++ b) p.2 + k := by
    have hl : (w.length:ℝ) ≤ k := by simp [w]
    have e := L_replace a w (zeros k) b p.2
    have hw : a ++ w ++ b = p.1 := splice_win _ _ _
    rw [hw] at e
    linarith
  have h₂ : L a s + L b r ≤ through p i s.length := by
    have hb : w ++ b = p.1.drop i := by
      unfold w win b
      rw [← List.drop_drop, List.take_append_drop]
    unfold through
    rw [he, List.append_assoc, List.take_left, List.drop_left, ← hb]
    exact add_le_add_right (L_mono (List.sublist_append_right ..) (List.sublist_append_right ..)) _
  let v := u.take (2*k)
  let q := u.drop (2*k) ++ r
  have hv : v.length = min (2*k) u.length := List.length_take
  refine ⟨s,v,q, ?_, hv.trans_le (min_le_left _ _), ?_, z, hz, ?_, ?_, ?_⟩
  · simp only [v, q, List.append_assoc, ← List.append_assoc (u.take _), List.take_append_drop, he]
  · unfold deficit
    change L (a ++ zeros k ++ b) p.2 = L a s + z + L b r at hs
    linarith only [hs,h₁,h₂,hz]
  · rw [hv, Nat.cast_min]
    exact le_min (by push_cast; linarith) (L_le_right _ _)
  · intro h
    have hvu : v = u := List.take_of_length_le (by omega)
    rw [hvu]
    exact L_const_le _ _ _
  · rw [show splice p.1 i k (zeros k) = a ++ zeros k ++ b from rfl, hs]
    exact add_le_add_right (L_mono (.refl b) (List.sublist_append_right ..)) _

/-- The deterministic alternative in Section 5. -/
theorem zero_loss_or_cut (hp : Priced k h l ρ τ i p) (hg : InteriorGap k ρ τ) (hr : 0 ≤ ρ)
    (ht : 0 ≤ τ) :
    τ*k ≤ loss (zeros k) i p ∨
      ∃ j ≤ p.2.length, Irregular k h l τ (win p.2 j (2*k)) ∧ deficit p i j ≤ 2*k := by
  obtain ⟨s,v,q,he,hv,hd,z,hzk,hzv,hzc,hs⟩ := forced_piece p i k
  by_cases bad : Irregular k h l τ (win p.2 s.length (2*k))
  · exact Or.inr ⟨s.length, by rw [he]; simp, bad, hd⟩
  left
  have pref : v <+: win p.2 s.length (2*k) := by
    rw [he, win, List.append_assoc, List.drop_left, List.take_append, List.take_of_length_le hv]
    exact ⟨_, rfl⟩
  obtain ⟨hc,hf⟩ := regular_prefix bad pref
  rw [loss, len_zeros]
  have pos : 0 ≤ τ*k := by positivity
  rcases le_or_gt (v.length:ℝ) ((1/2+ρ)*k) with hlo|hlo
  · linarith only [pos, hp.low _ hlo, keep_cuts p i k h he, hf h (by simp), hs, hzv]
  rcases le_or_gt ((2-ρ)*k) (v.length:ℝ) with hhi|hhi
  · linarith only [pos, hp.high _ hhi, keep_cuts p i k l he, hf l (by simp), hs, hzk]
  have hlt : v.length < 2*k := by
    have hv' : (v.length:ℝ) < 2*(k:ℝ) := by nlinarith
    exact_mod_cast hv'
  linarith only [pos, hp.center, keep_cuts p i k k he, hg _ hlo hhi, hf k (by simp), hs, hzc hlt, hc]

theorem count_mean (n : ℕ) :
    (U n).E (fun y ↦ (y.count false:ℝ)) = (n:ℝ)/2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [E_succ]
    simp [Law.E_add, ih]
    ring

theorem bitLip_count (n : ℕ) : BitLip n (fun y ↦ (y.count false:ℝ)) := by
  intro a b v w _
  cases v <;> cases w <;> simp [List.count_append] <;> linarith

theorem E_take (h : m ≤ n) (f : Word → ℝ) :
    (U n).E (fun y ↦ f (y.take m)) = (U m).E f := by
  rw [E_split h]
  apply Law.E_congr
  intro a ha
  rw [← (U (n-m)).E_const (f a)]
  apply Law.E_congr
  intro b _
  rw [← mem_U.mp ha, List.take_left]

theorem irregular_at_length (ht : 0 < τ) (hn : n ≤ 2*k) (hvn : m ≤ n) (h l : ℕ) :
    (U n).P (fun y ↦ ((y.take m).count false:ℝ) > (m:ℝ)/2 + τ*k ∨
      ∃ a ∈ ({h,k,l} : Finset ℕ), fresh a (y.take m) < M a m - τ*k) ≤
    4 * exp (-(τ^2*k)) := by
  let R := exp (-(τ^2*k))
  let A := fun v : Word ↦ (v.count false:ℝ) > (m:ℝ)/2 + τ*k
  let C := fun (a : ℕ) (v : Word) ↦ fresh a v < M a m - τ*k
  have hm : (m:ℝ) ≤ 2*(k:ℝ) := by exact_mod_cast (hvn.trans hn)
  have he : exp ((2*τ)^2*m/8 - (2*τ)*(τ*k)) ≤ R := by
    apply exp_le_exp.mpr
    linarith [mul_le_mul_of_nonneg_left hm (sq_nonneg τ)]
  have ha : (U m).P A ≤ R := by
    refine le_trans ((U m).P_le ?_) (((bitLip_count m).unit.upper (s := 2*τ)
      (by positivity) (τ*k)).trans he)
    intro v _ hv
    rw [count_mean]
    exact le_of_lt hv
  have hc (a : ℕ) : (U m).P (C a) ≤ R := by
    refine le_trans ((U m).P_le ?_) (((bitLip_fresh m a).unit.lower (s := 2*τ)
      (by positivity) (τ*k)).trans he)
    intro v _ hv
    rw [E_fresh]
    exact le_of_lt hv
  have b : (U m).P (fun v ↦ A v ∨ ∃ a ∈ ({h,k,l} : Finset ℕ), C a v) ≤
      (U m).P A + (U m).P (C h) + (U m).P (C k) + (U m).P (C l) := by
    simp only [Law.P, ← Law.E_add]
    apply Law.E_mono
    intro v
    simp only [mem_insert, mem_singleton, or_and_right, exists_or, exists_eq_left]
    unfold ind
    split_ifs <;> norm_num ; tauto
  have bt := b.trans (add_le_add (add_le_add (add_le_add ha (hc h)) (hc k)) (hc l))
  rw [show (4:ℝ) * exp (-(τ^2*k)) = R+R+R+R by unfold R; ring]
  refine le_trans ?_ bt
  exact le_of_eq (E_take hvn (fun v ↦ ind (A v ∨ ∃ a ∈ ({h,k,l} : Finset ℕ), C a v)))

theorem irregular_bound (ht : 0 < τ) (hn : n ≤ 2*k) (h l : ℕ) :
    (U n).P (Irregular k h l τ) ≤ ((2:ℝ)*k+1)*4 * exp (-(τ^2*k)) := by
  let q := fun m (y : Word) ↦ ((y.take m).count false:ℝ) > (m:ℝ)/2 + τ*k ∨
    ∃ a ∈ ({h,k,l} : Finset ℕ), fresh a (y.take m) < M a m - τ*k
  refine ((U n).union_bound (range (n+1)) q ?_).trans ?_
  · rintro y hy ⟨m,hm,he⟩
    exact ⟨m, mem_range.mpr (Nat.lt_succ_iff.mpr ((mem_U.mp hy) ▸ hm)), he⟩
  · refine (sum_le_card_nsmul _ _ _ (fun m hm ↦
      irregular_at_length ht hn (Nat.lt_succ_iff.mp (mem_range.mp hm)) h l)).trans ?_
    rw [card_range, nsmul_eq_mul, Nat.cast_succ, mul_assoc _ 4]
    gcongr
    exact_mod_cast hn

end Waterman
