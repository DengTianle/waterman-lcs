module

public import Formalization.Chain

/-!
# Charging data-dependent choices to the generating sum

Every ordered subfamily of disjoint failed slabs contributes its
exponential weight. We can therefore take the logarithm before averaging
over the two original words.
-/

@[expose] public section
noncomputable section
open Real Finset Classical
namespace Waterman.Slab

variable {s m n g t d R i : ℕ} {c u : ℝ} {p : Input} {w v : Place m} {z : Tag m}
    {A : Place m → Prop} {D : Data m → Prop} {S : Finset ℕ} {f : ℕ → Tag m}

structure Ready (p : Input) (u : ℝ) (m s i : ℕ) : Prop where
  inside : Inside p i u
  x : Ordinary p.1 i s
  y : ∀ j ∈ cuts p i u, Ordinary p.2 j s
  room : i+s < p.1.length
  stop : Stop p u m s i

structure Witness (p : Input) (u : ℝ) (s : ℕ) (D : Data m → Prop) (i : ℕ) (z : Tag m) : Prop where
  ready : Ready p u m s i
  desc : Describes p u s i z
  fails : D (read s (i,z) p)

theorem Witness.fits (h : Witness p u s D i z) (hp : p ∈ (pair n n).supp) : Fits n s (i,z) := by
  obtain ⟨hx,hy⟩ := mem_pair.mp hp
  refine ⟨h.ready.room.le.trans_eq hx,fun a ↦ (h.desc.fit a).trans_eq hy,?_⟩
  exact fun a b ne ↦ le_trans (by omega) (h.desc.apart a b ne)

def DisjointRows (s : ℕ) (f : ℕ → Tag m) (S : Finset ℕ) :=
  ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Away s (i,f i) (j,f j)

theorem term_le_Z (hg : g ∈ range R) (hv : v.2 ∈ near z s g) (hi : v.1 = t+g-n)
    (d : ℕ) (D : Data m → Prop) (p : Input) (A : Place m → Prop) :
    term n s D A v g (Z n s D d (t+g+1) (R-(g+1)) v.2 (extend s A v)) p ≤
      Z n s D (d+1) t R z A p := by
  rw [Z]
  refine le_add_of_nonneg_of_le (exp_pos _).le ?_
  refine le_trans ?_ (single_le_sum (fun g _ ↦ sum_nonneg fun v _ ↦
    term_nonneg (fun _ ↦ Z_nonneg ..) ..) hg)
  refine le_trans ?_ (single_le_sum (fun v _ ↦ term_nonneg (fun _ ↦ Z_nonneg ..) ..) hv)
  rw [← hi,Prod.mk.eta]

theorem chain_le (hp : p ∈ (pair n n).supp)
    (hw : ∀ i ∈ S, Witness p u s D i (f i)) (ha : ∀ i ∈ S, A (i,f i))
    (hx : ∀ i ∈ S, t ≤ n+i ∧ n+i < t+R)
    (hz : ∀ i ∈ S, f i ∈ near z s (n+i-t))
    (hd : DisjointRows s f S) (hl : S.card ≤ d) :
    exp (S.card - rate s*R) ≤ Z n s D d t R z A p := by
  induction d generalizing S t R z A with
  | zero =>
    rw [Nat.eq_zero_of_le_zero hl,Nat.cast_zero,zero_sub]
    exact Z_base ..
  | succ d ih =>
    rcases S.eq_empty_or_nonempty with rfl|h
    · simp only [card_empty,Nat.cast_zero,zero_sub]
      exact Z_base ..
    let i := S.min' h
    have hi : i ∈ S := S.min'_mem h
    have h₀ := hw i hi
    let g := n+i-t
    obtain ⟨h₁,h₂⟩ := hx i hi
    have hg : g < R := by unfold g; omega
    have he : t+g = n+i := by unfold g; omega
    refine le_trans ?_ (term_le_Z (v := (i,f i)) (mem_range.mpr hg) (hz i hi)
      (by simp only [he]; omega) d D p A)
    rw [term,ite_eq_left ⟨h₀.fits hp,ha i hi⟩,ind_of_true h₀.fails,one_mul]
    have hj (j : ℕ) (hj : j ∈ S.erase i) : i < j :=
      lt_of_le_of_ne (S.min'_le j (mem_erase.mp hj).2) (mem_erase.mp hj).1.symm
    have hcard : S.card = (S.erase i).card+1 := (card_erase_add_one hi).symm
    have htail : exp ((S.erase i).card - rate s*(↑(R-(g+1)):ℝ)) ≤
        Z n s D d (t+g+1) (R-(g+1)) (f i) (extend s A (i,f i)) p := by
      apply ih (fun j hj ↦ hw j (mem_erase.mp hj).2)
      · intro j h
        exact ⟨ha j (mem_erase.mp h).2, hd i hi j (mem_erase.mp h).2 (hj j h).ne⟩
      · intro j h
        have := hx j (mem_erase.mp h).2
        have := hj j h
        omega
      · intro j h
        have hw' := hw j (mem_erase.mp h).2
        exact next_near h₀.desc hw'.desc h₀.ready.inside hw'.ready.inside hw'.ready.x hw'.ready.y
          (by have := hj j h; unfold gapN; omega)
      · exact fun _ ha _ hb ↦ hd _ (mem_erase.mp ha).2 _ (mem_erase.mp hb).2
      · omega
    refine le_trans ?_ (mul_le_mul_of_nonneg_left htail (exp_pos _).le)
    rw [weight,← exp_add,exp_le_exp,hcard,Nat.cast_sub (by omega : g+1 ≤ R)]
    push_cast
    linarith

def capacity (n s : ℕ) (D : Data m → Prop) (p : Input) :=
  log (Z n s D (n+1) 0 (2*n+1) (initial m) (fun _ ↦ True) p) + rate s*(↑(2*n+1):ℝ)

theorem capacity_bound (hm : 0 < m) (hp : p ∈ (pair n n).supp)
    (hw : ∀ i ∈ S, Witness p u s D i (f i)) (hd : DisjointRows s f S) :
    (S.card:ℝ) ≤ capacity n s D p := by
  have hx : S ⊆ range (n+1) := by
    intro i hi
    have := (hw i hi).ready.inside.lt.trans_eq (mem_pair.mp hp).1
    exact mem_range.mpr (by omega)
  unfold capacity
  rw [← sub_le_iff_le_add,← exp_le_exp,exp_log ((exp_pos _).trans_le (Z_base ..))]
  refine chain_le hp hw (fun _ _ ↦ trivial) ?_ ?_ hd
    ((card_le_card hx).trans_eq (card_range _))
  · intro i hi
    have := mem_range.mp (hx hi)
    omega
  · intro i hi
    apply first_near hm (hw i hi).desc
    rw [(mem_pair.mp hp).2]
    omega

theorem E_capacity (ht : TestBound n s D c) (hc : Affordable m s c) :
    (pair n n).E (capacity n s D) ≤ rate s*(↑(2*n+1):ℝ) := by
  unfold capacity
  rw [Law.E_add,Law.E_const]
  apply add_le_of_nonpos_left
  apply Law.E_le_of_exp
  simp only [exp_log ((exp_pos _).trans_le (Z_base ..)),exp_zero]
  exact E_Z ht hc ..

end Waterman.Slab
