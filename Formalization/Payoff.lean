module

public import Formalization.Leading

/-!
# Deterministic and conditional score accounting (27)

The payoff is the edited score minus the number of deletions required to
embed the edited first word into the proposed replacement.
-/

@[expose] public section
noncomputable section
open List
namespace Waterman
open Waterman.Path

variable {B a q : ℕ} {A : Pieces} {x y z u w : Word} {p : Input}

def payoff (p : Input) (u : Word) := score p - width p + L p.1 u

theorem payoff_le (p : Input) (u : Word) : payoff p u ≤ L u p.2 := by
  rw [payoff,score,width,L_comm p.1 u]
  linarith [L_triangle u p.1 p.2]

theorem payoff_ham (p : Input) (h : u.length = w.length) :
    payoff p u - ham u w ≤ payoff p w := by
  unfold payoff
  linarith [L_ham h,L_triangle p.1 u w]

theorem payoff_append (p v : Input) (u w : Word) :
    payoff p u + payoff v w ≤ payoff (concat p v) (u ++ w) := by
  simp only [payoff,score,width,concat,length_append,Nat.cast_add]
  linarith [L_append p.1 v.1 p.2 v.2,L_append p.1 v.1 u w]

theorem payoff_copy (p : Input) (w : Word) :
    payoff (copyPiece p) w = L (p.2.drop (canon p.1 p.2).lead) w := by
  have he (j : ℕ) : L (p.2.drop j) p.2 = (p.2.drop j).length :=
    le_antisymm (L_le_left ..) (by
      simpa using L_mono (Sublist.refl (p.2.drop j)) (drop_sublist j p.2))
  simp [payoff,score,width,copyPiece,Path.input,he]

theorem L_pad (hx : x.length = y.length) (a j : ℕ) (u : Word) :
    min (x.length:ℝ) a - j - ham x y ≤ L (x.drop j) (y.take a ++ u) := by
  have hh := L_ham (x := x.take a) (y := y.take a) (by simp [hx])
  have hm := L_mono (take_sublist a x) (sublist_append_left (y.take a) u)
  have hr := L_replace [] (x.take j) [] (x.drop j) (y.take a ++ u)
  simp only [nil_append,take_append_drop] at hr
  rw [length_take,Nat.cast_min,min_comm] at hh
  have ht : ((x.take j).length:ℝ) ≤ j := by exact_mod_cast length_take_le j x
  linarith [ham_take x y a]

theorem supply_payoff (p : Input) (hy : y.length = p.2.length) (c : Bool)
    (hu : u ∈ (supply p.1.length p.2.length c p.1 y).supp) :
    score p + (if c then gain p - ham p.2 y else 0) ≤ payoff (change p c) u := by
  cases c with
  | false =>
    have he : u = p.1 := Law.mem_point.mp hu
    simp [change,he,payoff,width]
  | true =>
    simp only [change,ite_true,payoff_copy]
    by_cases h : p.1 = []
    · simp only [gain,room,h,length_nil,Nat.cast_zero,min_eq_right (Nat.cast_nonneg _)]
      unfold penalty
      linarith [L_nonneg (p.2.drop (canon [] p.2).lead) u,waits_nonneg false p.2,
        waits_nonneg true p.2,ham_nonneg p.2 y]
    simp only [supply,ite_true,Law.mem_map] at hu
    obtain ⟨v,_,rfl⟩ := hu
    rw [gain,room]
    linarith only [L_pad hy.symm p.1.length (canon p.1 p.2).lead v,lead_penalty h]

def credits (B : ℕ) : Pieces → Word → List ℝ
  | [], _ => []
  | p::A, y => (gain p - ham p.2 (y.take B))::credits B A (y.drop B)

@[simp] theorem credits_len (B : ℕ) (A : Pieces) (y : Word) :
    (credits B A y).length = A.length := by
  induction A generalizing y with
  | nil => rfl
  | cons p A ih => simp [credits,ih]

theorem credits_sum (hw : ∀ p ∈ A, p.2.length = B) (hy : y.length = B*A.length) :
    (credits B A y).sum = (A.map gain).sum - ham (join A).2 y := by
  induction A generalizing y with
  | nil => simp at hy; simp [hy,credits,ham]
  | cons p A ih =>
    have hp := hw p mem_cons_self
    rw [length_cons,Nat.mul_succ] at hy
    have ht : (y.drop B).length = B*A.length := by simp [hy]
    have he : ham (join (p::A)).2 y = ham p.2 (y.take B) + ham (join A).2 (y.drop B) := by
      rw [← ham_append (show p.2.length = (y.take B).length by simp [hp,hy]),take_append_drop]
      rfl
    rw [credits,sum_cons,map_cons,sum_cons,ih (fun _ h ↦ hw _ (mem_cons_of_mem _ h)) ht,he]
    ring

theorem rebuild_payoff (hw : ∀ p ∈ A, p.2.length = B) (hy : y.length = B*A.length)
    (hz : z.length = A.length)
    (hu : u ∈ (rebuild B (lengths A) z (join A).1 y).supp) :
    (A.map score).sum + weighted (credits B A y) z ≤ payoff (join (edit A z)) u := by
  induction A generalizing z u y with
  | nil => simp [credits,weighted,edit,payoff,score,width]
  | cons p A ih =>
    have hp := hw p mem_cons_self
    rw [length_cons,Nat.mul_succ] at hy
    cases z with
    | nil => simp at hz
    | cons c z =>
      have ht : (y.drop B).length = B*A.length := by simp [hy]
      have he : (y.take B).length = p.2.length := by simp [hp,hy]
      change u ∈ (rebuild B (p.1.length::lengths A) (c::z) (p.1 ++ (join A).1) y).supp at hu
      rw [rebuild,take_left,drop_left,Law.mem_bind] at hu
      obtain ⟨v,hv,hu⟩ := hu
      obtain ⟨w,hw',rfl⟩ := (Law.mem_map _).mp hu
      have hi := ih (fun x hx ↦ hw x (mem_cons_of_mem _ hx)) ht (Nat.succ.inj hz) hw'
      have hs := supply_payoff p he c (u := v) (by rwa [hp])
      rw [map_cons,sum_cons,credits,weighted,zipWith_cons_cons,sum_cons,edit_cons,join_cons]
      apply le_trans _ (payoff_append ..)
      unfold weighted at hi
      linarith only [hi,hs]

theorem payoff_local (S : Scheme) (hq : 0 < q) (hp : p.2.length = B*(S.l*q))
    (hy : y.length = B*(S.l*q)) :
    score p + S.d*(((blocks B (S.l*q) p).map gain).sum - ham p.2 y) ≤
    (S.draw q).E (fun z ↦ (rebuild B (splitSizes B (S.l*q) p) z p.1 y).E
      (payoff (output B (S.l*q) p z))) := by
  have hq' := Nat.mul_pos S.pos hq
  have h := division_blocks hq' hp
  have ht : y.length = B*(blocks B (S.l*q) p).length := hy.trans (congrArg (B*·) h.count.symm)
  refine le_trans (b := (S.draw q).E fun z ↦
    ((blocks B (S.l*q) p).map score).sum + weighted (credits B (blocks B (S.l*q) p) y) z) ?_ ?_
  · rw [Law.E_add,Law.E_const,S.density_draw q _ (by rw [credits_len,h.count]),
      scores_blocks hq' hp,credits_sum (fun _ hx ↦ h.width hx) ht,join_blocks hq' hp]
  · apply Law.E_le
    intro z hz
    apply Law.const_le_E
    intro u hu
    exact rebuild_payoff (fun _ hx ↦ h.width hx) ht ((S.count_draw _ _ hz).trans h.count.symm)
      (by rw [join_blocks hq' hp]; exact hu)

end Waterman
