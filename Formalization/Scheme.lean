module

public import Formalization.Halving

/-!
# Nested choices of blocks

A scheme is the law of the selection bits on one outermost group.
Different groups are independent. The density identity is linear, with
arbitrary deterministic weighteds assigned to the basic blocks.
-/

@[expose] public section
noncomputable section
open Real Filter List
namespace Waterman

variable {α : Type} {B l d q m n : ℕ} {μ : Law Word} {A : List α} {z : Word}

def batches (μ : Law (List α)) (n : ℕ) := (μ.iid n).map List.flatten

@[simp] theorem E_batches_zero (μ : Law (List α)) (f : List α → ℝ) :
    (batches μ 0).E f = f [] := rfl

@[simp] theorem E_batches_succ (μ : Law (List α)) (n : ℕ) (f : List α → ℝ) :
    (batches μ (n+1)).E f = μ.E (fun x ↦ (batches μ n).E (fun y ↦ f (x ++ y))) := rfl

theorem batches_add (μ : Law (List α)) (a b : ℕ) (f : List α → ℝ) :
    (batches μ (a+b)).E f =
      (batches μ a).E (fun x ↦ (batches μ b).E (fun y ↦ f (x ++ y))) := by
  induction a generalizing f with
  | zero => simp
  | succ a ih =>
    simp only [Nat.succ_add,E_batches_succ,ih,append_assoc]

theorem batches_mul (μ : Law (List α)) (a b : ℕ) :
    batches (batches μ a) b = batches μ (a*b) := by
  induction b with
  | zero => ext; simp
  | succ b ih =>
    ext f
    rw [E_batches_succ,ih,Nat.mul_succ,Nat.add_comm,batches_add]

theorem mem_batches_succ {μ : Law (List α)} :
    A ∈ (batches μ (n+1)).supp ↔ ∃ x ∈ μ.supp, ∃ y ∈ (batches μ n).supp, A = x ++ y := by
  have eq : batches μ (n+1) = μ.bind fun x ↦ (batches μ n).map fun y ↦ x ++ y := by ext; rfl
  rw [eq,Law.mem_bind]
  simp only [Law.mem_map,eq_comm]

theorem Law.Count.batches {μ : Law (List α)} (h : μ.Count l) (q : ℕ) :
    (Waterman.batches μ q).Count (l*q) := by
  induction q with
  | zero => simp [Count,Waterman.batches,Law.iid]
  | succ q ih =>
    intro A hA
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_batches_succ.mp hA
    simp [h x hx,ih y hy,Nat.mul_succ,Nat.add_comm]

def weighted (f : List ℝ) (z : Word) := (zipWith (fun x c ↦ if c then x else 0) f z).sum

theorem weighted_append {f : List ℝ} (h : f.length = z.length) (g : List ℝ) (y : Word) :
    weighted (f ++ g) (z ++ y) = weighted f z + weighted g y := by
  rw [weighted,zipWith_append h,sum_append]; rfl

@[simp] theorem weighted_zero (f : List ℝ) : weighted f (replicate f.length false) = 0 := by
  induction f with
  | nil => rfl
  | cons x f ih =>
    unfold weighted at *
    simp [replicate_succ,ih]

structure Scheme where
  l : ℕ
  pos : 0 < l
  coins : Law Word
  len : coins.Count l
  d : ℝ
  dpos : 0 < d
  dle : d ≤ 1
  density : ∀ f : List ℝ, f.length = l → coins.E (weighted f) = d*f.sum

namespace Scheme
variable (S : Scheme)

def base : Scheme where
  l := 1
  pos := one_pos
  coins := Law.point [true]
  len := by simp [Law.Count]
  d := 1
  dpos := one_pos
  dle := le_rfl
  density := by
    intro f h
    obtain ⟨x,rfl⟩ := List.length_eq_one_iff.mp h
    simp [weighted]

def draw (q : ℕ) := batches S.coins q

theorem count_draw (q : ℕ) : (S.draw q).Count (S.l*q) := S.len.batches q

theorem density_draw (q : ℕ) (f : List ℝ) (hf : f.length = S.l*q) :
    (S.draw q).E (weighted f) = S.d*f.sum := by
  induction q generalizing f with
  | zero => simp at hf; simp [draw,hf,weighted]
  | succ q ih =>
    rw [Nat.mul_succ] at hf
    have hl : (f.take S.l).length = S.l := by simp [hf]
    have hr : (f.drop S.l).length = S.l*q := by simp [hf]
    rw [draw,E_batches_succ]
    have he (x : Word) (hx : x ∈ S.coins.supp) :
        (batches S.coins q).E (fun y ↦ weighted f (x ++ y)) =
          weighted (f.take S.l) x + S.d*(f.drop S.l).sum := by
      rw [← ih _ hr,draw,← (batches S.coins q).E_const (weighted _ x),← Law.E_add]
      apply Law.E_congr
      intro y _
      rw [← weighted_append (hl.trans (S.len _ hx).symm),take_append_drop]
    rw [Law.E_congr _ he,Law.E_add,S.density _ hl,Law.E_const,← mul_add,← sum_append,
      take_append_drop]

def thin (d : ℕ) (hd : 0 < d) (t : Rate) : Scheme where
  l := S.l*d
  pos := Nat.mul_pos S.pos hd
  coins := t.mix (Law.point (replicate (S.l*d) false)) (S.draw d)
  len := by
    intro x hx
    rcases t.mem_mix.mp hx with h|h
    · rw [Law.mem_point.mp h,length_replicate]
    · exact S.count_draw _ _ h
  d := t.s*S.d
  dpos := mul_pos t.pos S.dpos
  dle := (mul_le_of_le_one_left S.dpos.le t.lt.le).trans S.dle
  density := by
    intro f hf
    have e := weighted_zero f
    rw [hf] at e
    rw [Rate.E_mix,Law.E_point,e,S.density_draw d f hf]
    ring

/-- Channel on a single group. -/
def channel (B : ℕ) (p : Input) := S.coins.map (output B S.l p)

theorem local_channel (B : ℕ) : Local (B*S.l) (S.channel B) := by
  intro p hp w hw
  obtain ⟨z,hz,rfl⟩ := (Law.mem_map _).mp hw
  have h := output_len S.pos hp (S.len _ hz)
  rwa [hp] at h

/-- Whole-word output law, with q complete groups. -/
def result (B m q : ℕ) :=
  (pair m ((B*S.l)*q)).bind fun w ↦ (S.draw q).map (output B (S.l*q) w)

theorem result_length (hq : 0 < q) (B m : ℕ) :
    ∀ p ∈ (S.result B m q).supp,
      p.2.length = (B*S.l)*q ∧ p.1.length ≤ m + (B*S.l)*q := by
  intro p hp
  obtain ⟨w,hw,hp⟩ := (Law.mem_bind _).mp hp
  obtain ⟨z,hz,rfl⟩ := (Law.mem_map _).mp hp
  obtain ⟨hx,hy⟩ := mem_pair.mp hw
  obtain ⟨e,g⟩ := output_len (Nat.mul_pos S.pos hq) (hy.trans (Nat.mul_assoc ..))
    (S.count_draw _ _ hz)
  rw [e,hy]
  exact ⟨rfl,by rwa [hx,hy] at g⟩

def expand (d : ℕ) (hd : 0 < d) : Scheme where
  l := S.l*d
  pos := Nat.mul_pos S.pos hd
  coins := S.draw d
  len := S.count_draw d
  d := S.d
  dpos := S.dpos
  dle := S.dle
  density := S.density_draw d

theorem result_expand (d : ℕ) (hd : 0 < d) (B m q : ℕ) :
    (S.expand d hd).result B m q = S.result B m (d*q) := by
  simp only [result,draw,expand,batches_mul,Nat.mul_assoc]

theorem channel_thin (d : ℕ) (hd : 0 < d) (t : Rate) {p : Input}
    (hp : p.2.length = B*(S.l*d)) :
    (S.thin d hd t).channel B p = diluted t ((S.expand d hd).channel B) p := by
  ext f
  simp only [channel,thin,expand,diluted,Law.E_map,Rate.E_mix,Law.E_point,
    output_false (Nat.mul_pos S.pos hd) hp]

end Scheme

end Waterman
