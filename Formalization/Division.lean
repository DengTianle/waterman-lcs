module

public import Formalization.Copy
public import Formalization.Renewal

/-!
# Recovering the edited blocks

We put each horizontal run into the preceding block (an initial run goes
into the first block). This includes the outer runs in the first and last
blocks, so no separate boundary data has to be charged for entropy.
-/

@[expose] public section
noncomputable section
open List
namespace Waterman
open Waterman.Path Move

abbrev Pieces := List Input

def join (A : Pieces) : Input := ((A.map Prod.fst).flatten, (A.map Prod.snd).flatten)

@[simp] theorem join_nil : join [] = ([],[]) := rfl
@[simp] theorem join_cons (p : Input) (A : Pieces) : join (p::A) = concat p (join A) := rfl
@[simp] theorem join_append (A B : Pieces) : join (A ++ B) = concat (join A) (join B) := by
  simp [join, concat]

def Path.clean : Path → Prop
  | H _::_ => False
  | _ => True

variable {a p u v t : Path} {b q d : ℕ} {A Z : Pieces} {w : Input}

theorem Path.clean.left (h : clean (p ++ t)) : clean p := by
  cases p with
  | nil => trivial
  | cons s p => cases s <;> exact h

theorem Path.clean.append (h : clean p) (g : clean t) : clean (p ++ t) := by
  cases p with
  | nil => exact g
  | cons s p => cases s <;> exact h

theorem Path.clean.copy (h : clean p) : clean p.copy := by
  cases p with
  | nil => trivial
  | cons s p => cases s <;> simp_all [Path.copy,clean]

theorem Path.clean.eq_nil (h : clean p) (e : (Y p).length = 0) : p = [] := by
  cases p with
  | nil => rfl
  | cons s p => cases s <;> simp_all [clean]

theorem clean_split (p : Path) (h : b ≤ (Y p).length) :
    ∃ u v, p = u ++ v ∧ (Y u).length = b ∧ clean v := by
  induction p generalizing b with
  | nil =>
    simp at h
    exact ⟨[],[],rfl,h.symm, trivial⟩
  | cons s p ih =>
    cases s with
    | H c =>
      obtain ⟨u,v,rfl,hu,hv⟩ := ih h
      exact ⟨H c::u,v,rfl,hu,hv⟩
    | D c =>
      cases b with
      | zero => exact ⟨[],_,rfl,rfl,trivial⟩
      | succ b =>
        obtain ⟨u,v,rfl,hu,hv⟩ := ih (Nat.le_of_succ_le_succ h)
        exact ⟨D c::u,v,rfl,by simp [hu],hv⟩
    | V c =>
      cases b with
      | zero => exact ⟨[],_,rfl,rfl,trivial⟩
      | succ b =>
        obtain ⟨u,v,rfl,hu,hv⟩ := ih (Nat.le_of_succ_le_succ h)
        exact ⟨V c::u,v,rfl,by simp [hu],hv⟩

theorem clean_unique (h : a ++ p = u ++ v) (e : (Y a).length = (Y u).length)
    (hp : clean p) (hv : clean v) : a = u ∧ p = v := by
  rcases append_eq_append_iff.mp h with ⟨s,rfl,rfl⟩|⟨s,rfl,rfl⟩
  · simp at e
    simp [hp.left.eq_nil (by simp [e])]
  · simp at e
    simp [hv.left.eq_nil (by simp [e])]

/-- The successive word pairs obtained by cutting after every b letters of Y. -/
inductive Division (b : ℕ) : ℕ → Path → Pieces → Prop
  | nil : Division b 0 [] []
  | cons {a p : Path} {q : ℕ} {A : Pieces} (len : (Y a).length = b)
      (next : clean p) (rest : Division b q p A) :
      Division b (q+1) (a ++ p) (a.input::A)

namespace Division

theorem exists_of_len (p : Path) (hq : 0 < q) (h : (Y p).length = b*q) :
    ∃ A, Division b q p A := by
  induction q generalizing p with
  | zero => omega
  | succ q ih =>
    cases q with
    | zero =>
      simp at h
      exact ⟨[p.input], by simpa using (cons h (p := []) trivial nil)⟩
    | succ q =>
      rw [Nat.mul_succ] at h
      obtain ⟨u,v,rfl,hu,hv⟩ := clean_split p (b := b) (by omega)
      rw [Y_append,length_append,hu] at h
      obtain ⟨A,hA⟩ := ih v (by omega) (by omega)
      exact ⟨_,cons hu hv hA⟩

theorem unique (h : Division b q p A) (g : Division b q p Z) : A = Z := by
  induction h generalizing Z with
  | nil => cases g; rfl
  | @cons a p q A len next _ ih =>
    generalize he : a ++ p = t at g
    cases g with
    | cons len' next' rest =>
      obtain ⟨rfl,rfl⟩ := clean_unique he (len.trans len'.symm) next next'
      rw [ih rest]

theorem count (h : Division b q p A) : A.length = q := by
  induction h <;> simp_all

theorem length (h : Division b q p A) : (Y p).length = b*q := by
  induction h <;> simp_all [Nat.mul_succ,Nat.add_comm]

theorem width (h : Division b q p A) (hw : w ∈ A) : w.2.length = b := by
  induction h with
  | nil => simp at hw
  | cons len _ _ ih =>
    rcases mem_cons.mp hw with rfl|hm
    · exact len
    · exact ih hm

theorem joins (h : Division b q p A) : join A = p.input := by
  induction h <;> simp_all [concat,Path.input]

theorem scores (h : Division b q p A) (hc : Can p) : (A.map score).sum = p.val := by
  induction h with
  | nil => simp
  | cons _ _ _ ih =>
    simp [ih hc.suffix,score,Path.input,show L _ _ = _ from hc.prefix_path.best]

theorem append (h : Division b q p A) (g : Division b d t Z) (ht : clean t) :
    Division b (q+d) (p ++ t) (A ++ Z) := by
  induction h with
  | nil => simpa using g
  | cons len next _ ih =>
    rw [append_assoc,cons_append,Nat.succ_add]
    exact cons len (next.append ht) ih

end Division

def blocks (b q : ℕ) (w : Input) : Pieces :=
  open Classical in
  if h : ∃ A, Division b q (canon w.1 w.2) A then h.choose else []

theorem division_blocks (hq : 0 < q) (h : w.2.length = b*q) :
    Division b q (canon w.1 w.2) (blocks b q w) := by
  have e := Division.exists_of_len (canon w.1 w.2) hq (b := b) (by simpa)
  rw [blocks,dite_eq_left e]
  exact e.choose_spec

theorem Division.recover (h : Division b q p A) (hc : Can p) :
    blocks b q (join A) = A := by
  rw [h.joins,Path.input]
  have he : Division b q (canon (X p) (Y p)) A := by rwa [hc.eq_canon]
  unfold blocks

  rw [dite_eq_left ⟨_,he⟩]
  exact Division.unique (Exists.choose_spec _) he

theorem join_blocks (hq : 0 < q) (h : w.2.length = b*q) :
    join (blocks b q w) = w := by
  rw [(division_blocks hq h).joins]
  simp [Path.input]

theorem scores_blocks (hq : 0 < q) (h : w.2.length = b*q) :
    ((blocks b q w).map score).sum = score w := by
  rw [(division_blocks hq h).scores (can_canon ..),val_canon]; rfl

theorem Division.refine_blocks (h : Division (b*d) q p A) (hc : Can p) (hd : 0 < d) :
    Division b (d*q) p (A.map (blocks b d)).flatten := by
  induction h with
  | nil => simpa using Division.nil (b := b)
  | @cons a p q A len next _ ih =>
    have g := division_blocks (w := a.input) hd (b := b) len
    simp only [Path.input,hc.prefix_path.eq_canon] at g
    rw [map_cons,flatten_cons,Nat.mul_succ,Nat.add_comm]
    exact g.append (ih hc.suffix) next

theorem blocks_refine (hd : 0 < d) (hq : 0 < q) (h : w.2.length = (b*d)*q) :
    blocks b (d*q) w = ((blocks (b*d) q w).map (blocks b d)).flatten :=
  (division_blocks (Nat.mul_pos hd hq) (by rwa [← Nat.mul_assoc])).unique
    ((division_blocks hq h).refine_blocks (can_canon ..) hd)

def copyPiece (w : Input) : Input := (canon w.1 w.2).copy.input

def change (w : Input) (c : Bool) : Input := if c then copyPiece w else w

def edit (A : Pieces) (z : Word) : Pieces := zipWith change A z

def output (b q : ℕ) (w : Input) (z : Word) : Input := join (edit (blocks b q w) z)

@[simp] theorem change_y (w : Input) (c : Bool) : (change w c).2 = w.2 := by
  cases c <;> simp [change,copyPiece,Path.input]

theorem change_x (w : Input) (c : Bool) :
    (change w c).1.length ≤ w.1.length + w.2.length := by
  cases c <;> simp [change,copyPiece,Path.input]; omega

@[simp] theorem edit_cons (x : Input) (A : Pieces) (c : Bool) (z : Word) :
    edit (x::A) (c::z) = change x c::edit A z := rfl

theorem edit_append {z : Word} (h : A.length = z.length) (y : Word) :
    edit (A ++ Z) (z ++ y) = edit A z ++ edit Z y := zipWith_append h

theorem edit_false (A : Pieces) : edit A (replicate A.length false) = A := by
  induction A with
  | nil => rfl
  | cons _ _ ih => simp [replicate_succ,change,ih]

theorem edit_len {z : Word} (h : A.length = z.length) :
    (join (edit A z)).2 = (join A).2 ∧
    (join (edit A z)).1.length ≤ (join A).1.length + (join A).2.length := by
  induction A generalizing z with
  | nil => simp [edit]
  | cons w A ih =>
    cases z with
    | nil => simp at h
    | cons c z =>
      obtain ⟨e,f⟩ := ih (z := z) (by simpa using h)
      simp only [edit_cons,join_cons,concat,change_y,e,length_append]
      exact ⟨trivial,by have := change_x w c; omega⟩

theorem Division.edited (h : Division b q p A) (hc : Can (a ++ p)) {z : Word}
    (hz : z.length = q) : ∃ t, Division b q t (edit A z) ∧ Can (a ++ t) ∧ (clean p → clean t) := by
  induction h generalizing a z with
  | nil =>
    simp at hz
    subst z
    exact ⟨[],.nil,hc,id⟩
  | @cons u p q A len next _ ih =>
    cases z with
    | nil => simp at hz
    | cons c z =>
      rw [← append_assoc] at hc
      have ex : ∃ v, change u.input c = v.input ∧ (Y v).length = b ∧ Can (a ++ v ++ p) ∧
          (clean u → clean v) := by
        cases c
        · exact ⟨u,rfl,len,hc,id⟩
        · refine ⟨u.copy,?_,by simp [len],hc.copy,clean.copy⟩
          simp [change,copyPiece,Path.input,hc.prefix_path.suffix.eq_canon]
      obtain ⟨v,he,hl,hc',hv⟩ := ex
      obtain ⟨t,ht,gt,kt⟩ := ih hc' (Nat.succ.inj hz)
      rw [edit_cons,he]
      exact ⟨v ++ t,cons hl (kt next) ht,by rwa [← append_assoc],
        fun ht' ↦ (hv ht'.left).append (kt next)⟩

theorem blocks_output (hq : 0 < q) (h : w.2.length = b*q) {z : Word} (hz : z.length = q) :
    blocks b q (output b q w z) = edit (blocks b q w) z := by
  obtain ⟨t,e,c,_⟩ := (division_blocks hq h).edited (a := []) (can_canon ..) hz
  exact e.recover c

theorem output_len (hq : 0 < q) (h : w.2.length = b*q) {z : Word} (hz : z.length = q) :
    (output b q w z).2 = w.2 ∧ (output b q w z).1.length ≤ w.1.length + w.2.length := by
  have e := edit_len ((division_blocks hq h).count.trans hz.symm)
  rwa [join_blocks hq h] at e

theorem output_false (hq : 0 < q) (h : w.2.length = b*q) :
    output b q w (replicate q false) = w := by
  have e := edit_false (blocks b q w)
  rw [(division_blocks hq h).count] at e
  rw [output,e,join_blocks hq h]

end Waterman
