module

public import Formalization.Division
public import Formalization.Along
public import Formalization.ListLaw

/-!
# Pooled blocks (Section 7)

The start of an X piece may depend on the entire pair. The generating
function for chains of disjoint hits bounds the pooled probability even
under this dependence. It allows repeated X cuts and empty X pieces.
-/

@[expose] public section
noncomputable section
open Real Filter Finset
namespace Waterman

variable {m n b q d : ℕ} {r : ℝ} {p w : Input} {A : Pieces} {E : Input → Prop}

def samples (m b q : ℕ) := (pair m (b*q)).map (blocks b q)
def pooled (m b q : ℕ) := (samples m b q).pool

theorem count_samples (hq : 0 < q) (m b : ℕ) : (samples m b q).Count q := by
  intro A hA
  obtain ⟨w,hw,rfl⟩ := (Law.mem_map _).mp hA
  exact (division_blocks hq (mem_pair.mp hw).2).count

theorem E_pooled (hq : 0 < q) (m b : ℕ) (f : Input → ℝ) :
    q * (pooled m b q).E f = (pair m (b*q)).E (fun w ↦ ((blocks b q w).map f).sum) :=
  (count_samples hq m b).E_pool f

theorem pooled_width (hq : 0 < q) (hp : p ∈ (pooled m b q).supp) : p.2.length = b := by
  obtain ⟨A,hA,hp⟩ := ((count_samples hq m b).mem_pool hq).mp hp
  obtain ⟨w,hw,rfl⟩ := (Law.mem_map _).mp hA
  exact (division_blocks hq (mem_pair.mp hw).2).width hp

theorem pooled_score (hq : 0 < q) (m b : ℕ) :
    q * (pooled m b q).E score = M m (b*q) := by
  rw [E_pooled hq]
  exact Law.E_congr _ fun _ hw ↦ scores_blocks hq (mem_pair.mp hw).2

def width (p : Input) : ℝ := p.1.length

@[simp] theorem sum_width (A : Pieces) : (A.map width).sum = width (join A) := by
  induction A with
  | nil => simp [width]
  | cons w A ih => simp only [List.map_cons,List.sum_cons,ih]; simp [width,concat]

theorem pooled_width_mean (hq : 0 < q) (m b : ℕ) :
    q * (pooled m b q).E width = m := by
  rw [E_pooled hq]
  conv_rhs => rw [← (pair m (b*q)).E_const (m:ℝ)]
  apply Law.E_congr
  intro w hw
  obtain ⟨hx,hy⟩ := mem_pair.mp hw
  rw [sum_width,join_blocks hq hy,width,hx]

theorem E_swap (m n : ℕ) (f : Input → ℝ) :
    (pair m n).E (fun p ↦ f p.swap) = (pair n m).E f := Law.comm (U m) (U n) (fun x y ↦ f (y,x))

theorem pair_swap (m n : ℕ) : (pair m n).map Prod.swap = pair n m := by
  ext f
  exact E_swap .. 

/-- Count hits in a partition, keeping an arbitrary prefix before the
first tested piece so non-hits can be skipped. -/
theorem pieces_hits (hr : 0 < r) (E : Input → Prop) (hw : ∀ p ∈ A, p.2.length = b)
    (hd : A.length ≤ d) (u : Input) :
    exp ((A.map (fun p ↦ ind (E p.swap))).sum -
      r*((concat u (join A)).2.length + (concat u (join A)).1.length)) ≤
      Hit.Z b E r d (concat u (join A)).swap := by
  induction A generalizing d u with
  | nil =>
    refine le_trans ?_ (Hit.Z_base ..)
    simp only [Hit.base,List.map_nil,List.sum_nil,Prod.fst_swap]
    apply exp_le_exp.mpr
    linarith [mul_nonneg hr.le (Nat.cast_nonneg (α := ℝ) (concat u (join [])).1.length)]
  | cons p A ih =>
    have hp := hw p List.mem_cons_self
    have hm := fun x h ↦ hw x (List.mem_cons_of_mem p h)
    rw [List.map_cons,List.sum_cons,join_cons]
    by_cases hit : E p.swap
    · cases d with
      | zero => simp at hd
      | succ d =>
        rw [ind_of_true hit,add_comm 1]
        let z := (concat u (concat p (join A))).swap
        have hx : u.2.length + b ≤ z.1.length := by simp [z,concat,hp,← Nat.add_assoc]
        have hy : u.1.length + p.1.length ≤ z.2.length := by simp [z,concat,← Nat.add_assoc]
        have he : rect z u.2.length u.1.length b p.1.length = p.swap := by
          simp [z,rect,concat,win,← hp,Prod.swap]
        have ht : after z (u.2.length+b) (u.1.length+p.1.length) = (join A).swap := by
          simp [z,after,Prod.swap,concat,← hp,← List.length_append,← List.append_assoc]
        apply Hit.exp_count_of_first hr hx hy (he.symm ▸ hit)
        rw [ht]
        simpa only [concat,List.nil_append,Prod.fst_swap,Prod.snd_swap] using
          ih hm (Nat.le_of_succ_le_succ hd) ([],[])
    · rw [ind_of_false hit,zero_add]
      simpa only [concat,List.append_assoc] using ih hm (by simp at hd; omega : A.length ≤ d)
        (concat u p)

theorem E_hits (hq : 0 < q) (hb : 0 < b) (hr : 0 < r)
    (he : ∀ n, exp 1 * refMass b n E ≤ (1-exp (-r))^2) (m : ℕ) :
    q * (pooled m b q).P (fun p ↦ E p.swap) ≤ r*((↑(b*q):ℝ)+m) := by
  rw [Law.P,E_pooled hq]
  refine le_trans ?_ (Hit.E_cap hb hr he q (b*q) m)
  rw [← E_swap m (b*q)]
  apply Law.E_le
  intro w hw
  have hy := (mem_pair.mp hw).2
  have hg := division_blocks hq hy
  have hh := pieces_hits hr E (fun _ h ↦ hg.width h) hg.count.le ([],[])
  rw [join_blocks hq hy] at hh
  exact Hit.le_cap hh

theorem pooled_hits (hq : 0 < q) (hb : 0 < b) (hm : m ≤ 2*(b*q)) (hr : 0 < r)
    (he : ∀ n, exp 1 * refMass b n E ≤ (1-exp (-r))^2) :
    (pooled m b q).P (fun p ↦ E p.swap) ≤ 3*b*r := by
  apply le_of_mul_le_mul_left _ (Nat.cast_pos (α := ℝ) |>.mpr hq)
  refine le_trans (E_hits hq hb hr he _) ?_
  have h : (m:ℝ) ≤ 2*(b*q:ℕ) := by exact_mod_cast hm
  push_cast at *
  nlinarith [mul_le_mul_of_nonneg_right h hr.le]

end Waterman
