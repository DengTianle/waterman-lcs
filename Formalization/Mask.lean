module

public import Formalization.Record

/-!
# The selection mask on X

Only the lengths of the X pieces are needed to convert a block selection
into a mask. A reference that works for every such list of lengths lets us
bound information without conditioning on the list itself.
-/

@[expose] public section
noncomputable section
open Filter Real List
namespace Waterman

variable {B d q m a n : ℕ} {P Q : Law Word} {r u v : ℝ} {ns : List ℕ} {z : Word}

def mask (ns : List ℕ) (z : Word) : Word := (zipWith replicate ns z).flatten

@[simp] theorem mask_cons (a : ℕ) (ns : List ℕ) (c : Bool) (z : Word) :
    mask (a::ns) (c::z) = replicate a c ++ mask ns z := by simp [mask]

theorem mask_append (h : ns.length = z.length) (τ : List ℕ) (y : Word) :
    mask (ns ++ τ) (z ++ y) = mask ns z ++ mask τ y := by
  rw [mask,zipWith_append h,flatten_append]; rfl

theorem mask_repl (ns : List ℕ) (c : Bool) :
    mask ns (replicate ns.length c) = replicate ns.sum c := by
  induction ns with
  | nil => rfl
  | cons a ns ih => simp [replicate_succ,ih]

theorem length_mask (h : ns.length = z.length) : (mask ns z).length = ns.sum := by
  induction ns generalizing z with
  | nil => simp [mask]
  | cons a ns ih =>
    cases z with
    | nil => simp at h
    | cons c z => simp [ih (z := z) (Nat.succ.inj h)]

namespace Record

def decode : ℕ → List Slot → Word
  | _, [] => []
  | i+1, _::w => decode i w
  | 0, none::w => false::decode 0 w
  | 0, some (a,x)::w => x ++ decode (a-1) w

theorem decode_wait (i : ℕ) (w : List Slot) :
    decode i (replicate i none ++ w) = decode 0 w := by
  induction i <;> simp [replicate_succ,decode, *]

theorem decode_blank (a : ℕ) (w : List Slot) :
    decode 0 (replicate a none ++ w) = replicate a false ++ decode 0 w := by
  induction a <;> simp [replicate_succ,decode, *]

/-- An encoding works before any suffix. This is the invariant used for
independent concatenation of consecutive intervals. -/
def Encodes (ν : Law Slot) (a : ℕ) (P : Law Word) (u : ℝ) : Prop :=
  ∃ Z : Law (List Slot), Budget Z (ν.iid a) u ∧
    ∀ (w : List Slot) (f : Word → ℝ), Z.E (fun z ↦ f (decode 0 (z ++ w))) =
      P.E (fun x ↦ f (x ++ decode 0 w))

namespace Encodes

variable {ν : Law Slot}

theorem budget (h : Encodes ν a P u) : Budget P ((ν.iid a).map (decode 0)) u := by
  obtain ⟨Z,hZ,hd⟩ := h
  have e : Z.map (decode 0) = P := by
    ext f
    simpa [decode] using hd [] f
  rw [← e]
  exact hZ.map _

theorem mono (h : Encodes ν a P u) (e : u ≤ v) : Encodes ν a P v := by
  obtain ⟨Z,hZ,hd⟩ := h
  exact ⟨Z,hZ.mono e,hd⟩

theorem nil (ν : Law Slot) : Encodes ν 0 (Law.point []) 0 :=
  ⟨Law.point [], Budget.refl _,fun _ _ ↦ rfl⟩

theorem append (h : Encodes ν a P u) (g : Encodes ν n Q v) :
    Encodes ν (a+n) (P.bind fun x ↦ Q.map (fun y ↦ x ++ y)) (u+v) := by
  obtain ⟨Z,hZ,hd⟩ := h
  obtain ⟨Y,hY,he⟩ := g
  refine ⟨_,hZ.append hY,?_⟩
  intro w f
  simp only [Law.E_bind,Law.E_map,append_assoc]
  rw [Law.comm Z Y,Law.E_congr Y (fun y _ ↦ hd (y ++ w) f)]
  rw [Law.comm Y P]
  exact P.E_congr fun x _ ↦ he w (fun t ↦ f (x ++ t))

end Encodes

def chosen (t : Rate) (a : ℕ) (P : Law Word) := t.mix (Law.point (replicate a false)) P

theorem encode_chosen (hr : 0 < r) (hr' : r ≤ 1/2) (t : Rate) (ha : a ≤ m)
    (R : Ref) (h : Budget P (R a) u) (hl : P.Count a) :
    Encodes (refSlot hr t R m) a (chosen t a P)
      (t.s*(u + 2*geomCost r + 3*r*a)) := by
  cases a with
  | zero =>
    have he : P = Law.point [] := by
      ext f
      rw [Law.E_point,← P.E_const (f [])]
      exact Law.E_congr _ fun _ hx ↦ by rw [eq_nil_of_length_eq_zero (hl _ hx)]
    have hg : chosen t 0 P = Law.point [] := by
      rw [he]; ext; simp [chosen]; ring
    rw [hg]
    exact (Encodes.nil _).mono (mul_nonneg t.pos.le (by
      simp; linarith [h.nonneg,geomCost_nonneg hr]))
  | succ a =>
    have hb := Budget.blanks (blank_cost hr hr' t R m) a
    have ht := (start_cost hr t ha h).cons hb
    refine ⟨_,ht.mono ?_,?_⟩
    · push_cast
      linarith [show 0 ≤ t.s*r from mul_nonneg t.pos.le hr.le]
    · intro w f
      simp only [Law.E_bind,Law.E_map,Law.E_point,start,chosen,Rate.E_mix,cons_append,
        decode,Nat.add_sub_cancel,decode_wait,decode_blank,replicate_succ]

end Record

namespace Scheme

open Record

variable (S : Scheme)

def masks (ns : List ℕ) (q : ℕ) := (S.draw q).map (mask ns)

theorem count_masks (h : ns.length = S.l*q) : (S.masks ns q).Count ns.sum := by
  intro z hz
  obtain ⟨z,hz2,rfl⟩ := (Law.mem_map _).mp hz
  exact length_mask (h.trans (S.count_draw _ _ hz2).symm)

def Private (B : ℕ) (ω : ℝ) : Prop :=
  ∃ R : Ref, ∀ q (ns : List ℕ), ns.length = S.l*q →
    Budget (S.masks ns q) (R ns.sum) (ω*S.d*(↑(B*ns.length) + ns.sum:ℝ))

theorem base_draw (q : ℕ) : base.draw q = Law.point (replicate q true) := by
  induction q with
  | zero => ext; rfl
  | succ q ih =>
    ext f
    unfold draw at *
    rw [E_batches_succ,ih,Law.E_point,replicate_succ]
    rfl

theorem base_private (B : ℕ) {ω : ℝ} (hω : 0 ≤ ω) : base.Private B ω := by
  refine ⟨fun a ↦ Law.point (replicate a true),?_⟩
  intro q ns hns
  change ns.length = 1*q at hns
  rw [one_mul] at hns
  have he : base.masks ns q = Law.point (replicate ns.sum true) := by
    rw [masks,base_draw,← hns]
    ext f
    simp [mask_repl]
  rw [he]
  exact (Budget.refl _).mono (mul_nonneg (mul_nonneg hω base.dpos.le) (by positivity))

theorem masks_decomp (hd : 0 < d) (t : Rate) (h : ns.length = S.l*d) (τ : List ℕ) (q : ℕ) :
    (S.thin d hd t).masks (ns ++ τ) (q+1) =
    (chosen t ns.sum (S.masks ns d)).bind (fun x ↦
      ((S.thin d hd t).masks τ q).map fun y ↦ x ++ y) := by
  let T := S.thin d hd t
  have e : T.coins.map (mask ns) = chosen t ns.sum (S.masks ns d) := by
    ext f
    have h₀ := mask_repl ns false
    rw [h] at h₀
    simp only [T,thin,chosen,masks,Law.E_map,Rate.E_mix,Law.E_point,h₀]
  rw [← e]
  change T.masks _ _ = (T.coins.map _).bind (fun x ↦ (T.masks _ _).map _)
  ext f
  simp only [masks,draw,Law.E_map,Law.E_bind,E_batches_succ]
  apply Law.E_congr
  intro z hz
  have he : ns.length = z.length := h.trans (T.len z hz).symm
  exact Law.E_congr _ fun y _ ↦ congrArg f (mask_append he τ y)

theorem masks_encode {ω : ℝ} (R : Ref) (h : ∀ q (ns : List ℕ), ns.length = S.l*q →
    Budget (S.masks ns q) (R ns.sum) (ω*S.d*(↑(B*ns.length) + ns.sum:ℝ)))
    (hr : 0 < r) (hr' : r ≤ 1/2) (hd : 0 < d) (t : Rate)
    (hns : ns.length = S.l*d*q) (hm : ns.sum ≤ m) :
    Encodes (refSlot hr t R m) ns.sum ((S.thin d hd t).masks ns q)
      (t.s*(ω*S.d*(↑(B*ns.length) + ns.sum:ℝ) + 2*geomCost r*q + 3*r*ns.sum)) := by
  induction q generalizing ns with
  | zero =>
    simp at hns
    subst ns
    simp only [length_nil,sum_nil,mul_zero,Nat.cast_zero,add_zero]
    exact Encodes.nil _
  | succ q ih =>
    let σ := ns.take (S.l*d)
    let τ := ns.drop (S.l*d)
    have e : σ ++ τ = ns := take_append_drop ..
    rw [Nat.mul_succ] at hns
    have hσ : σ.length = S.l*d := by simp [σ,hns]
    have hτ : τ.length = S.l*d*q := by simp [τ,hns]
    have he : σ.sum + τ.sum ≤ m := by rwa [← sum_append,e]
    have ha := encode_chosen hr hr' t (show σ.sum ≤ m by omega) R (h d σ hσ)
      (S.count_masks hσ)
    have hb := ih hτ (by omega)
    rw [← e,sum_append,length_append,S.masks_decomp hd t hσ]
    apply (ha.append hb).mono
    push_cast
    exact le_of_eq (by ring)

theorem private_thin {ω ε : ℝ} (h : S.Private B ω) (hε : 0 < ε) :
    ∀ᶠ b : ℕ in atTop, ∀ (d : ℕ) (hd : 0 < d), b = B*(S.l*d) →
      ∀ t : Rate, (S.thin d hd t).Private B (ω+ε) := by
  obtain ⟨R,hR⟩ := h
  let r := min (1/2) (ε*S.d/3)
  have hr : 0 < r := lt_min (by norm_num) (by have := S.dpos; positivity)
  have hr' : r ≤ 1/2 := min_le_left ..
  have hs : 3*r ≤ ε*S.d := by linarith [show r ≤ ε*S.d/3 from min_le_right ..]
  filter_upwards [eventually_absorb (2*geomCost r) (mul_pos hε S.dpos)] with b hb
  intro d hd he t
  refine ⟨fun a ↦ ((refSlot hr t R a).iid a).map (decode 0),?_⟩
  intro q ns hns
  change ns.length = S.l*d*q at hns
  apply (S.masks_encode R hR hr hr' hd t hns le_rfl).budget.mono
  change _ ≤ (ω+ε)*(t.s*S.d)*_
  have e : B*ns.length = b*q := by simp only [hns,he,Nat.mul_assoc]
  rw [e]
  rw [Nat.cast_mul]
  linarith only [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hb
    (Nat.cast_nonneg (α := ℝ) q)) t.pos.le,
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hs
    (Nat.cast_nonneg (α := ℝ) ns.sum)) t.pos.le]

end Scheme
end Waterman
