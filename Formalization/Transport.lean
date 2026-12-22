module

public import Formalization.Coupling

/-!
# Transport on the binary cube (24)

Use the exponential-moment form of the inequality, with a free parameter
s, so that costs on conditional spaces can be averaged before choosing s.
-/

@[expose] public section
noncomputable section
open Real List
namespace Waterman

variable {α : Type} {μ ν : Law Word} {m n : ℕ} {s c d : ℝ} {x y z : Word}

def ham : Word → Word → ℝ
  | a::x, b::y => ind (a ≠ b) + ham x y
  | _, _ => 0

theorem ham_comm (x y : Word) : ham x y = ham y x := by
  induction x generalizing y with
  | nil => cases y <;> rfl
  | cons a x ih =>
    cases y with
    | nil => rfl
    | cons b y => rw [ham,ham,ih y,ne_comm]

theorem ham_nonneg (x y : Word) : 0 ≤ ham x y := by
  induction x generalizing y with
  | nil => cases y <;> simp [ham]
  | cons a x ih =>
    cases y with
    | nil => exact le_rfl
    | cons b y => exact add_nonneg (ind_nonneg _) (ih y)

theorem ham_append (h : x.length = y.length) (v w : Word) :
    ham (x ++ v) (y ++ w) = ham x y + ham v w := by
  induction x generalizing y with
  | nil => simp [eq_nil_of_length_eq_zero h.symm,ham]
  | cons a x ih =>
    cases y with
    | nil => simp at h
    | cons b y => rw [cons_append,cons_append,ham,ham,ih (Nat.succ.inj h),add_assoc]

theorem ham_take (x y : Word) (n : ℕ) : ham (x.take n) (y.take n) ≤ ham x y := by
  induction n generalizing x y with
  | zero => exact ham_nonneg x y
  | succ n ih =>
    cases x with
    | nil => cases y <;> simp [ham]
    | cons a x =>
      cases y with
      | nil => exact le_rfl
      | cons b y => exact add_le_add_right (ih x y) _

theorem L_ham (h : x.length = y.length) : (x.length:ℝ) ≤ L x y + ham x y := by
  induction x generalizing y with
  | nil => simp [eq_nil_of_length_eq_zero h.symm,ham]
  | cons a x ih =>
    cases y with
    | nil => simp at h
    | cons b y =>
      have ht := ih (Nat.succ.inj h)
      rw [ham,length_cons,Nat.cast_succ]
      by_cases e : a = b
      · subst b
        rw [L_equal_heads,ind_of_false (not_not.mpr rfl)]
        linarith
      · rw [ind_of_true e]
        linarith [L_mono (sublist_cons_self a x) (sublist_cons_self b y)]

def distH (p : Input) := ham p.1 p.2

/-- Existence of a coupling with a linear bound on its mean Hamming cost. -/
def Moves (s : ℝ) (μ ν : Law Word) (c : ℝ) :=
  ∃ C : Law Input, Couples C μ ν ∧ s*C.E distH ≤ c

theorem Moves.mono (h : Moves s μ ν c) (he : c ≤ d) : Moves s μ ν d := by
  obtain ⟨C,hC,h⟩ := h
  exact ⟨C,hC,h.trans he⟩

theorem Moves.swap (h : Moves s μ ν c) : Moves s ν μ c := by
  obtain ⟨C,hC,h⟩ := h
  refine ⟨_,hC.swap,?_⟩
  rw [Law.E_map,show (fun p : Input ↦ distH p.swap) = distH by funext p; exact ham_comm ..]
  exact h

theorem Moves.bind {P : Law α} {f g : α → Law Word} {u : α → ℝ}
    (h : ∀ a ∈ P.supp, Moves s (f a) (g a) (u a)) :
    Moves s (P.bind f) (P.bind g) (P.E u) := by
  classical
  have hh (a : α) : ∃ C : Law Input, a ∈ P.supp →
      Couples C (f a) (g a) ∧ s*C.E distH ≤ u a := by
    by_cases ha : a ∈ P.supp
    · obtain ⟨C,hC⟩ := h a ha
      exact ⟨C,fun _ ↦ hC⟩
    · exact ⟨pair 0 0,fun e ↦ (ha e).elim⟩
  choose C hC using hh
  refine ⟨_,Couples.bind_of (k := C) (fun a ha ↦ (hC a ha).1),?_⟩
  rw [Law.E_bind,← Law.mul_E]
  exact P.E_le fun a ha ↦ (hC a ha).2

theorem Moves.kernel (h : Moves s μ ν c) :
    ∃ k : Word → Law Word, μ.bind k = ν ∧
      s*μ.E (fun x ↦ (k x).E (ham x)) ≤ c := by
  obtain ⟨C,hC,h⟩ := h
  refine ⟨C.kernel,hC.bind,?_⟩
  rw [← hC.joint] at h
  exact h

namespace BitCoupling

def table (p : ℝ) (a b : Bool) : ℝ :=
  match a,b with
  | true,true => min p (1/2)
  | true,false => p - min p (1/2)
  | false,true => 1/2 - min p (1/2)
  | false,false => 1/2 - p + min p (1/2)

theorem table_pos (μ : Law Bool) (a b : Bool) : 0 ≤ table (μ.mass true) a b := by
  have h := μ.mass_nonneg true
  have hl := μ.mass_le_one true
  cases a <;> cases b <;> simp only [table,min_def] <;> split <;> linarith

def couple (μ : Law Bool) : Law (Bool × Bool) where
  E f := ∑ p : Bool × Bool, table (μ.mass true) p.1 p.2 * f p
  norm := by simp [Fintype.sum_prod_type,table]; ring
  finite := ⟨Finset.univ,fun p ↦ table (μ.mass true) p.1 p.2,fun _ _ ↦ table_pos ..,
    fun _ ↦ rfl⟩

theorem E_couple (μ : Law Bool) (f : Bool × Bool → ℝ) :
    (couple μ).E f =
    min (μ.mass true) (1/2)*f (true,true) + (μ.mass true - min (μ.mass true) (1/2))*f (true,false)
    + ((1/2 - min (μ.mass true) (1/2))*f (false,true) +
      (1/2 - μ.mass true + min (μ.mass true) (1/2))*f (false,false)) := by
  simp [couple,Fintype.sum_prod_type,table]

theorem E_bool (μ : Law Bool) (f : Bool → ℝ) :
    μ.E f = μ.mass true*f true + (1-μ.mass true)*f false := by
  rw [Law.mass,Law.P,← μ.E_const 1,← Law.E_sub,← Law.E_mul,← Law.E_mul,← Law.E_add]
  apply Law.E_congr
  intro a _
  cases a <;> simp

theorem valid (μ : Law Bool) : Couples (couple μ) μ fairBit := by
  constructor <;> ext f <;> rw [Law.E_map,E_couple]
  · rw [E_bool μ]; ring
  · rw [E_fairBit]; ring

theorem bias (μ : Law Bool) :
    (couple μ).E (fun p ↦ ind (p.1 ≠ p.2)) = |μ.mass true - 1/2| := by
  rw [E_couple]
  rcases le_total (μ.mass true) (1/2) with h|h
  · rw [abs_of_nonpos (sub_nonpos.mpr h),min_eq_left h]; simp
  · rw [abs_of_nonneg (sub_nonneg.mpr h),min_eq_right h]; simp

theorem KL_fairBit (μ : Law Bool) : μ.KL fairBit = log 2 - μ.H := by
  have ht (a : Bool) : fairBit.mass a = (2:ℝ)⁻¹ := by
    cases a <;> simp [Law.mass,Law.P]
  rw [Law.KL_eq]
  simp only [ht,Law.E_const,log_inv]
  ring

theorem signed (μ : Law Bool) (s : ℝ) :
    s*(μ.mass true-1/2) ≤ log 2 - μ.H + s^2/8 := by
  have h : μ.AC fairBit := fun a _ ↦ by cases a <;> simp [fairBit]
  have he := h.variational (fun b ↦ s*(ind (b = true)-1/2)) (c := s^2/8) (by
    rw [E_fairBit,ind_of_true rfl,ind_of_false (by decide : false ≠ true),
      show s*((0:ℝ)-1/2) = -(s/2) by ring,show s*((1:ℝ)-1/2) = s/2 by ring,
      add_comm,← cosh_eq]
    apply (cosh_le_exp_half_sq _).trans
    exact exp_le_exp.mpr (by linarith))
  rw [KL_fairBit,Law.mul_E,Law.E_sub,Law.E_const] at he
  exact he

theorem cost (μ : Law Bool) (s : ℝ) :
    s*(couple μ).E (fun p ↦ ind (p.1 ≠ p.2)) ≤ log 2 - μ.H + s^2/8 := by
  rw [bias]
  rcases le_total (μ.mass true) (1/2) with h|h
  · rw [abs_of_nonpos (sub_nonpos.mpr h),mul_neg,← neg_mul]
    simpa only [neg_sq] using signed μ (-s)
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    exact signed μ s

end BitCoupling

def peel (x : Word) := (x.headD false,x.tail)

def attach (p : Bool × Word) : Word := p.1::p.2

theorem attach_peel (hx : x.length = n+1) : attach (peel x) = x := by
  cases x
  · simp at hx
  · rfl

theorem transport_cons (T : Law (Bool × Word)) (s : ℝ)
    (h : ∀ b ∈ (T.map Prod.fst).supp,
      Moves s (T.kernel b) (U n) (n*log 2 - (T.kernel b).H + s^2*n/8)) :
    Moves s (T.map attach) (U (n+1)) ((n+1:ℝ)*log 2 - T.H + s^2*(n+1)/8) := by
  let μ := T.map Prod.fst
  let C := BitCoupling.couple μ
  have hc : Couples C μ fairBit := BitCoupling.valid _
  have aux (b : Bool) : ∃ D : Law Input, b ∈ μ.supp →
      Couples D (T.kernel b) (U n) ∧ s*D.E distH ≤ n*log 2 - (T.kernel b).H + s^2*n/8 := by
    by_cases hb : b ∈ μ.supp
    · obtain ⟨D,hD⟩ := h b hb
      exact ⟨D,fun _ ↦ hD⟩
    · exact ⟨pair 0 0,fun he ↦ (hb he).elim⟩
  choose D hd using aux
  let Q := C.bind (fun p ↦ (D p.1).map fun z ↦ (p.1::z.1,p.2::z.2))
  refine ⟨Q,⟨?_,?_⟩,?_⟩
  · ext f
    rw [Law.E_map,Law.E_map]
    refine Eq.trans ?_ (T.E_kernel (fun b y ↦ f (b::y)))
    refine Eq.trans ?_ (hc.E_fst (fun b ↦ (T.kernel b).E (fun y ↦ f (b::y))))
    exact C.E_congr fun p hp ↦ (hd _ (hc.left hp)).1.E_fst (fun y ↦ f (p.1::y))
  · ext f
    have he : (U (n+1)).E f = fairBit.E (fun b ↦ (U n).E (fun y ↦ f (b::y))) := by
      rw [E_succ,E_fairBit]
    rw [Law.E_map,he]
    refine Eq.trans ?_ (hc.E_snd (fun b ↦ (U n).E (fun y ↦ f (b::y))))
    exact C.E_congr fun p hp ↦ (hd _ (hc.left hp)).1.E_snd (fun y ↦ f (p.2::y))
  · have eq : Q.E distH = C.E (fun p ↦ ind (p.1 ≠ p.2)) + μ.E (fun b ↦ (D b).E distH) := by
      simp only [Q,Law.E_bind,Law.E_map,distH,ham,Law.E_add,Law.E_const]
      rw [hc.E_fst (fun b ↦ (D b).E (fun z ↦ ham z.1 z.2))]
      rfl
    have ht := μ.E_le (fun b hb ↦ (hd b hb).2)
    simp only [Law.mul_E,Law.E_add,Law.E_sub,Law.E_const] at ht
    have hH : μ.E (fun b ↦ (T.kernel b).H) = T.H - μ.H := T.H_given
    rw [hH] at ht
    have he : s*C.E (fun p ↦ ind (p.1 ≠ p.2)) ≤ log 2 - μ.H + s^2/8 :=
      BitCoupling.cost μ s
    rw [eq]
    linarith only [ht,he]

/-- The coupling inequality (24) before optimization in s. -/
theorem transport (h : μ.Count n) (s : ℝ) :
    Moves s μ (U n) (n*log 2 - μ.H + s^2*n/8) := by
  induction n generalizing μ with
  | zero =>
    have he : μ = Law.point [] := by
      ext f
      rw [Law.E_point,← μ.E_const (f [])]
      exact μ.E_congr fun x hx ↦ by rw [eq_nil_of_length_eq_zero (h x hx)]
    have hu : U 0 = Law.point [] := by ext; simp
    rw [he,hu]
    refine ⟨Law.point ([],[]),⟨by ext; rfl,by ext; rfl⟩,?_⟩
    simp [Law.H,Law.mass,Law.P,distH,ham]
  | succ n ih =>
    let T := μ.map peel
    have he : T.map attach = μ := by
      rw [show T = μ.map peel from rfl,Law.map_map]
      exact Law.map_eq_self fun x hx ↦ attach_peel (h x hx)
    have hh : T.H = μ.H := μ.H_map_eq _ attach fun _ hx ↦ attach_peel (h _ hx)
    have ht (b : Bool) (hb : b ∈ (T.map Prod.fst).supp) : (T.kernel b).Count n := by
      intro y hy
      obtain ⟨x,hx,e⟩ := (Law.mem_map _).mp ((Law.mem_kernel hb).mp hy)
      have e' := congrArg Prod.snd e
      change x.tail = y at e'
      rw [← e',length_tail,h x hx,Nat.add_sub_cancel]
    have hc := transport_cons T s (fun b hb ↦ ih (ht b hb))
    rw [he,hh] at hc
    rw [Nat.cast_succ]
    exact hc

end Waterman
