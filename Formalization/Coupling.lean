module

public import Formalization.Scales

/-!
# Kernels, couplings and conditioning
-/

@[expose] public section
noncomputable section
open Real
namespace Waterman

variable {α β γ δ : Type}

namespace Law

variable {μ : Law α} {ν : Law β} {Q : Law (α × β)} {x : α} {y : β}

theorem E_map_eq {f : α → β} (h : μ.map f = ν) (g : β → ℝ) :
    μ.E (fun x ↦ g (f x)) = ν.E g := by rw [← h,E_map]

theorem E_bind_eq {k : α → Law β} (h : μ.bind k = ν) (g : β → ℝ) :
    μ.E (fun x ↦ (k x).E g) = ν.E g := by rw [← h,E_bind]

theorem bind_assoc (μ : Law α) (k : α → Law β) (l : β → Law γ) :
    (μ.bind k).bind l = μ.bind (fun x ↦ (k x).bind l) := by ext; rfl

theorem map_bind (μ : Law α) (f : α → β) (k : β → Law γ) :
    (μ.map f).bind k = μ.bind (fun x ↦ k (f x)) := by ext; rfl

theorem bind_map (μ : Law α) (k : α → Law β) (f : β → γ) :
    (μ.bind k).map f = μ.bind (fun x ↦ (k x).map f) := by ext; rfl

theorem map_const (μ : Law α) (y : β) : μ.map (fun _ ↦ y) = point y := by ext; simp

theorem bind_const (μ : Law α) (ν : Law β) : μ.bind (fun _ ↦ ν) = ν := by ext; simp

@[simp] theorem fst_prod (μ : Law α) (ν : Law β) : (μ.prod ν).map Prod.fst = μ := by
  ext; simp

@[simp] theorem snd_prod (μ : Law α) (ν : Law β) : (μ.prod ν).map Prod.snd = ν := by
  ext; simp

def kernel (Q : Law (α × β)) (x : α) := (Q.fiber Prod.fst x).map Prod.snd

theorem mem_kernel (hx : x ∈ (Q.map Prod.fst).supp) :
    y ∈ (Q.kernel x).supp ↔ (x,y) ∈ Q.supp := by
  rw [kernel,mem_map]
  constructor
  · rintro ⟨⟨a,b⟩,h,rfl⟩
    obtain ⟨h,he⟩ := (mem_fiber hx).mp h
    exact (show a = x from he) ▸ h
  · exact fun h ↦ ⟨(x,y),(mem_fiber hx).mpr ⟨h,rfl⟩,rfl⟩

@[simp] theorem joint_kernel (Q : Law (α × β)) : (Q.map Prod.fst).joint Q.kernel = Q := by
  ext f
  rw [E_joint]
  exact Q.disintegrate Prod.fst (fun x p ↦ f (x,p.2))

@[simp] theorem bind_kernel (Q : Law (α × β)) : (Q.map Prod.fst).bind Q.kernel = Q.map Prod.snd := by
  rw [← snd_joint,joint_kernel]

theorem E_kernel (Q : Law (α × β)) (g : α → β → ℝ) :
    (Q.map Prod.fst).E (fun x ↦ (Q.kernel x).E (g x)) = Q.E (fun p ↦ g p.1 p.2) := by
  conv_rhs => rw [← Q.joint_kernel]
  rfl

theorem H_kernel (Q : Law (α × β)) :
    Q.H = (Q.map Prod.fst).H + (Q.map Prod.fst).E (fun x ↦ (Q.kernel x).H) := by
  conv_lhs => rw [← Q.joint_kernel,H_joint]

theorem H_given (Q : Law (α × β)) :
    (Q.map Prod.fst).E (fun x ↦ (Q.kernel x).H) = Q.H - (Q.map Prod.fst).H := by
  linarith [Q.H_kernel]

theorem joint_stat (μ : Law α) (f : α → β) (g : α → γ) :
    (μ.map f).joint (fun y ↦ (μ.fiber f y).map g) = μ.map (fun x ↦ (f x,g x)) := by
  ext F
  exact μ.disintegrate f (fun y x ↦ F (y,g x))

theorem H_stat (μ : Law α) (f : α → β) (g : α → γ) :
    (μ.map (fun x ↦ (f x,g x))).H =
    (μ.map f).H + (μ.map f).E (fun y ↦ ((μ.fiber f y).map g).H) := by
  rw [← joint_stat,H_joint]

end Law

/-- A coupling with specified marginals. -/
structure Couples (Q : Law (α × β)) (μ : Law α) (ν : Law β) : Prop where
  fst : Q.map Prod.fst = μ
  snd : Q.map Prod.snd = ν

namespace Couples

variable {μ : Law α} {ν : Law β} {Q : Law (α × β)} {p : α × β}

theorem left (h : Couples Q μ ν) (hp : p ∈ Q.supp) : p.1 ∈ μ.supp := by
  rw [← h.fst]
  exact Law.map_mem hp _

theorem right (h : Couples Q μ ν) (hp : p ∈ Q.supp) : p.2 ∈ ν.supp := by
  rw [← h.snd]
  exact Law.map_mem hp _

theorem E_fst (h : Couples Q μ ν) (f : α → ℝ) :
    Q.E (fun p ↦ f p.1) = μ.E f := Law.E_map_eq h.fst f

theorem E_snd (h : Couples Q μ ν) (f : β → ℝ) :
    Q.E (fun p ↦ f p.2) = ν.E f := Law.E_map_eq h.snd f

theorem swap (h : Couples Q μ ν) : Couples (Q.map Prod.swap) ν μ :=
  ⟨(Law.map_map ..).trans h.snd,(Law.map_map ..).trans h.fst⟩

theorem prod (μ : Law α) (ν : Law β) : Couples (μ.prod ν) μ ν :=
  ⟨Law.fst_prod ..,Law.snd_prod ..⟩

theorem bind (h : Couples Q μ ν) : μ.bind Q.kernel = ν := by
  rw [← h.fst,Law.bind_kernel,h.snd]

theorem joint (h : Couples Q μ ν) : μ.joint Q.kernel = Q := by
  rw [← h.fst,Law.joint_kernel]

theorem map (h : Couples Q μ ν) (f : α → γ) (g : β → δ) :
    Couples (Q.map (fun p ↦ (f p.1,g p.2))) (μ.map f) (ν.map g) := by
  constructor <;> ext F
  · exact h.E_fst (fun a ↦ F (f a))
  · exact h.E_snd (fun b ↦ F (g b))

theorem bind_of {P : Law γ} {k : γ → Law (α × β)} {f : γ → Law α} {g : γ → Law β}
    (h : ∀ x ∈ P.supp, Couples (k x) (f x) (g x)) :
    Couples (P.bind k) (P.bind f) (P.bind g) := by
  constructor <;> rw [Law.bind_map]
  · exact Law.bind_congr fun x hx ↦ (h x hx).fst
  · exact Law.bind_congr fun x hx ↦ (h x hx).snd

theorem ac (h : Couples Q μ ν) : Q.AC (μ.prod ν) := by
  rw [← h.fst,← h.snd]
  exact Q.ac_product

theorem KL (h : Couples Q μ ν) : Q.KL (μ.prod ν) = Q.info := by
  rw [← h.fst,← h.snd]
  exact Q.KL_product

end Couples

end Waterman
