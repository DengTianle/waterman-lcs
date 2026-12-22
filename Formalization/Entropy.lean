module

public import Formalization.Embedding

/-!
# Entropy calculus for finite laws

All logarithms are natural. Conditional laws off the support can be chosen
arbitrarily. The chain rules only evaluate them at points of positive mass.
-/

@[expose] public section
noncomputable section
open Real Finset Classical
namespace Waterman.Law

variable {α β γ : Type} {μ ν ξ : Law α} {f : α → β} {x : α} {y : β}

theorem mass_le_one (μ : Law α) (x : α) : μ.mass x ≤ 1 := μ.P_le_one _

theorem sum_mass_le (μ : Law α) (s : Finset α) : ∑ x ∈ s, μ.mass x ≤ 1 := by
  have eq := μ.sum_E_of_subset (subset_union_left (s₂ := s)) (fun _ ↦ 1)
  simp only [mul_one,E_const] at eq
  exact (sum_le_sum_of_subset_of_nonneg subset_union_right
    (fun x _ _ ↦ μ.mass_nonneg x)).trans_eq eq.symm

theorem map_mem (h : x ∈ μ.supp) (f : α → β) : f x ∈ (μ.map f).supp :=
  (mem_map _).mpr ⟨_,h,rfl⟩

theorem bind_congr {k l : α → Law β} (h : ∀ x ∈ μ.supp, k x = l x) :
    μ.bind k = μ.bind l := by
  ext g
  exact μ.E_congr fun x hx ↦ congrArg (fun p : Law β ↦ p.E g) (h x hx)

theorem map_eq_self {f : α → α} (h : ∀ x ∈ μ.supp, f x = x) : μ.map f = μ :=
  (μ.map_congr (g := id) h).trans μ.map_id

theorem E_at (μ : Law α) (x : α) (g : α → ℝ) :
    μ.E (fun t ↦ ind (t = x) * g t) = μ.mass x * g x := by
  rw [mass,P,← E_mul]
  apply E_congr
  intro t _
  by_cases h : t = x <;> simp [h]

/-- Conditional law given the value of a statistic. -/
def fiber (μ : Law α) (f : α → β) (y : β) : Law α :=
  if h : y ∈ (μ.map f).supp then
    { E := fun g ↦ μ.E (fun x ↦ ind (f x = y) * g x) / (μ.map f).mass y
      norm := by
        simp only [mul_one]
        exact div_self ((mem_supp _).mp h).ne'
      finite := by
        refine ⟨μ.supp, fun x ↦ μ.mass x * ind (f x = y) / (μ.map f).mass y,
          fun x _ ↦ div_nonneg (mul_nonneg (μ.mass_nonneg x) (ind_nonneg _))
            (mass_nonneg ..), fun g ↦ ?_⟩
        rw [μ.sum_E,div_eq_mul_inv,sum_mul]
        exact sum_congr rfl fun _ _ ↦ by ring }
  else μ

theorem E_fiber (h : y ∈ (μ.map f).supp) (g : α → ℝ) :
    (μ.fiber f y).E g = μ.E (fun x ↦ ind (f x = y) * g x) / (μ.map f).mass y := by
  rw [fiber,dite_eq_left h]

theorem mass_fiber (h : y ∈ (μ.map f).supp) (x : α) :
    (μ.fiber f y).mass x = μ.mass x * ind (f x = y) / (μ.map f).mass y := by
  rw [mass,P,E_fiber h,← μ.E_at x (fun z ↦ ind (f z = y))]
  simp only [mul_comm]

theorem mem_fiber (h : y ∈ (μ.map f).supp) :
    x ∈ (μ.fiber f y).supp ↔ x ∈ μ.supp ∧ f x = y := by
  rw [mem_supp, mass_fiber h, div_pos_iff_of_pos_right ((mem_supp _).mp h)]
  by_cases e : f x = y <;> simp [e,mem_supp]

theorem own_fiber (h : x ∈ μ.supp) (f : α → β) : x ∈ (μ.fiber f (f x)).supp :=
  (mem_fiber (map_mem h f)).mpr ⟨h,rfl⟩

theorem disintegrate (μ : Law α) (f : α → β) (g : β → α → ℝ) :
    (μ.map f).E (fun y ↦ (μ.fiber f y).E (g y)) = μ.E (fun x ↦ g (f x) x) := by
  rw [sum_E]
  have he (y : β) (hy : y ∈ (μ.map f).supp) :
      (μ.map f).mass y * (μ.fiber f y).E (g y) = μ.E (fun x ↦ ind (f x = y) * g y x) := by
    rw [E_fiber hy,mul_div_cancel₀ _ ((mem_supp _).mp hy).ne']
  rw [sum_congr rfl he, ← E_sum]
  apply E_congr
  intro x hx
  simp [ind,ite_mul,map_mem hx f]

theorem average_fiber (μ : Law α) (f : α → β) (g : α → ℝ) :
    (μ.map f).E (fun y ↦ (μ.fiber f y).E g) = μ.E g :=
  μ.disintegrate f (fun _ ↦ g)

theorem bind_fiber (μ : Law α) (f : α → β) : (μ.map f).bind (μ.fiber f) = μ := by
  ext g
  exact average_fiber ..

def AC (μ ν : Law α) := μ.supp ⊆ ν.supp

theorem AC.refl (μ : Law α) : AC μ μ := Finset.Subset.refl _

theorem AC.map (h : AC μ ν) (f : α → β) : AC (μ.map f) (ν.map f) := by
  intro y hy
  obtain ⟨x,hx,rfl⟩ := (mem_map _).mp hy
  exact map_mem (h hx) f

theorem AC.fiber (h : AC μ ν) (hy : y ∈ (μ.map f).supp) :
    AC (μ.fiber f y) (ν.fiber f y) := by
  intro x hx
  obtain ⟨hx,e⟩ := (mem_fiber hy).mp hx
  exact (mem_fiber (h.map f hy)).mpr ⟨h hx,e⟩

theorem AC.bind {k l : α → Law β} (h : AC μ ν) (g : ∀ x ∈ μ.supp, AC (k x) (l x)) :
    AC (μ.bind k) (ν.bind l) := by
  intro y hy
  obtain ⟨x,hx,hy⟩ := (mem_bind _).mp hy
  exact (mem_bind _).mpr ⟨_,h hx,g x hx hy⟩

def H (μ : Law α) := -μ.E (fun x ↦ log (μ.mass x))

def KL (μ ν : Law α) := μ.E (fun x ↦ log (μ.mass x) - log (ν.mass x))

theorem KL_eq (μ ν : Law α) : μ.KL ν = -μ.H - μ.E (fun x ↦ log (ν.mass x)) := by
  rw [KL,H,E_sub,neg_neg]

@[simp] theorem KL_self (μ : Law α) : μ.KL μ = 0 := by simp [KL]

theorem H_nonneg (μ : Law α) : 0 ≤ μ.H := by
  rw [H,neg_nonneg]
  exact μ.E_le_const fun x _ ↦ log_nonpos (μ.mass_nonneg x) (μ.mass_le_one x)

theorem H_bound (μ : Law α) (g : α → ℝ) {c : ℝ} (h : ∑ x ∈ μ.supp, exp (g x) ≤ exp c) :
    μ.H + μ.E g ≤ c := by
  rw [H,neg_add_eq_sub,← E_sub]
  apply E_le_of_exp
  rw [sum_E]
  refine le_trans (le_of_eq (sum_congr rfl ?_)) h
  intro x hx
  have he := (mem_supp _).mp hx
  rw [exp_sub,exp_log he,mul_div_cancel₀ _ he.ne']

theorem H_cross (μ : Law α) (w : α → ℝ) {c : ℝ} (hw : ∀ x ∈ μ.supp, 0 < w x)
    (h : ∑ x ∈ μ.supp, w x ≤ exp c) : μ.H + μ.E (fun x ↦ log (w x)) ≤ c := by
  apply H_bound
  exact le_trans (le_of_eq (sum_congr rfl (fun x hx ↦ exp_log (hw x hx)))) h

theorem AC.KL_nonneg (h : AC μ ν) : 0 ≤ μ.KL ν := by
  rw [KL_eq]
  have he := μ.H_cross ν.mass (c := 0) (fun _ hx ↦ (mem_supp _).mp (h hx))
    (by rw [exp_zero]; exact ν.sum_mass_le _)
  linarith

theorem log_fiber (hx : x ∈ μ.supp) (f : α → β) :
    log ((μ.fiber f (f x)).mass x) = log (μ.mass x) - log ((μ.map f).mass (f x)) := by
  rw [mass_fiber (map_mem hx f),ind_of_true rfl,mul_one,
    log_div ((mem_supp _).mp hx).ne' ((mem_supp _).mp (map_mem hx f)).ne']

theorem H_chain (μ : Law α) (f : α → β) :
    μ.H = (μ.map f).H + (μ.map f).E (fun y ↦ (μ.fiber f y).H) := by
  unfold H
  rw [E_neg,disintegrate _ _ (fun y x ↦ log ((μ.fiber f y).mass x))]
  rw [E_congr μ (fun x hx ↦ log_fiber hx f),E_sub,E_map]
  ring

theorem H_map_le (μ : Law α) (f : α → β) : (μ.map f).H ≤ μ.H := by
  simpa only [H_chain μ f,le_add_iff_nonneg_right] using
    (show (μ.map f).H ≤ (μ.map f).H + (μ.map f).E (fun y ↦ (μ.fiber f y).H) from
      le_add_of_nonneg_right (E_nonneg _ fun _ ↦ H_nonneg _))

theorem H_map_eq (μ : Law α) (f : α → β) (g : β → α)
    (h : ∀ x ∈ μ.supp, g (f x) = x) : (μ.map f).H = μ.H := by
  apply le_antisymm (μ.H_map_le f)
  have he : (μ.map f).map g = μ := by rw [map_map]; exact map_eq_self h
  simpa only [he] using (μ.map f).H_map_le g

theorem AC.KL_chain (h : AC μ ν) (f : α → β) :
    μ.KL ν = (μ.map f).KL (ν.map f) +
      (μ.map f).E (fun y ↦ (μ.fiber f y).KL (ν.fiber f y)) := by
  unfold KL
  rw [disintegrate _ _ (fun y x ↦ log ((μ.fiber f y).mass x) - log ((ν.fiber f y).mass x)),
    E_map,← E_add]
  apply E_congr
  intro x hx
  rw [log_fiber hx,log_fiber (h hx)]
  ring

theorem AC.KL_map_le (h : AC μ ν) (f : α → β) : (μ.map f).KL (ν.map f) ≤ μ.KL ν := by
  rw [h.KL_chain f]
  exact le_add_of_nonneg_right (const_le_E _ fun _ hy ↦ (h.fiber hy).KL_nonneg)

def joint (μ : Law α) (k : α → Law β) := μ.bind fun x ↦ (k x).map fun y ↦ (x,y)

@[simp] theorem E_joint (μ : Law α) (k : α → Law β) (g : α × β → ℝ) :
    (μ.joint k).E g = μ.E fun x ↦ (k x).E fun y ↦ g (x,y) := rfl

@[simp] theorem mass_joint (μ : Law α) (k : α → Law β) (x : α) (y : β) :
    (μ.joint k).mass (x,y) = μ.mass x * (k x).mass y := by
  simp only [mass,P,E_joint,Prod.mk.injEq,ind_and,mul_E,E_at]

@[simp] theorem mem_joint {k : α → Law β} {p : α × β} :
    p ∈ (μ.joint k).supp ↔ p.1 ∈ μ.supp ∧ p.2 ∈ (k p.1).supp := by
  rcases p with ⟨x,y⟩
  simp only [joint,mem_bind,mem_map,Prod.mk.injEq]
  aesop

@[simp] theorem fst_joint (μ : Law α) (k : α → Law β) : (μ.joint k).map Prod.fst = μ := by
  ext
  simp

@[simp] theorem snd_joint (μ : Law α) (k : α → Law β) : (μ.joint k).map Prod.snd = μ.bind k := by
  ext
  rfl

theorem log_joint {k : α → Law β} (hx : x ∈ μ.supp) (hy : y ∈ (k x).supp) :
    log ((μ.joint k).mass (x,y)) = log (μ.mass x) + log ((k x).mass y) := by
  rw [mass_joint,log_mul ((mem_supp _).mp hx).ne' ((mem_supp _).mp hy).ne']

theorem H_joint (μ : Law α) (k : α → Law β) :
    (μ.joint k).H = μ.H + μ.E (fun x ↦ (k x).H) := by
  simp only [H,E_joint,E_neg,← neg_add,neg_inj,← E_add]
  apply E_congr
  intro x hx
  rw [E_congr (k x) (fun y hy ↦ log_joint hx (k := k) hy),E_add,E_const]

theorem H_prod (μ : Law α) (ν : Law β) : (μ.prod ν).H = μ.H + ν.H := by
  change (μ.joint (fun _ ↦ ν)).H = _
  rw [H_joint,E_const]

theorem AC.joint {k l : α → Law β} (h : AC μ ν) (g : ∀ x ∈ μ.supp, AC (k x) (l x)) :
    AC (μ.joint k) (ν.joint l) := by
  intro p hp
  obtain ⟨hx,hy⟩ := mem_joint.mp hp
  exact mem_joint.mpr ⟨h hx,g _ hx hy⟩

theorem AC.KL_joint {k l : α → Law β} (h : AC μ ν) (g : ∀ x ∈ μ.supp, AC (k x) (l x)) :
    (μ.joint k).KL (ν.joint l) = μ.KL ν + μ.E (fun x ↦ (k x).KL (l x)) := by
  simp only [KL,E_joint,← E_add]
  apply E_congr
  intro x hx
  conv_rhs => lhs; rw [← (k x).E_const (log _ - log _)]
  rw [← E_add]
  apply E_congr
  intro y hy
  rw [log_joint hx hy,log_joint (h hx) (g x hx hy)]
  ring

theorem AC.KL_bind_le {k l : α → Law β} (h : AC μ ν) (g : ∀ x ∈ μ.supp, AC (k x) (l x)) :
    (μ.bind k).KL (ν.bind l) ≤ μ.KL ν + μ.E (fun x ↦ (k x).KL (l x)) := by
  rw [← h.KL_joint g]
  simpa using (h.joint g).KL_map_le Prod.snd

theorem AC.KL_kernel_le (h : AC μ ν) (k : α → Law β) : (μ.bind k).KL (ν.bind k) ≤ μ.KL ν := by
  simpa using h.KL_bind_le (k := k) (l := k) (fun _ _ ↦ AC.refl _)

theorem AC.KL_prod {ρ σ : Law β} (h : AC μ ν) (g : AC ρ σ) :
    (μ.prod ρ).KL (ν.prod σ) = μ.KL ν + ρ.KL σ := by
  have e := h.KL_joint (k := fun _ ↦ ρ) (l := fun _ ↦ σ) (fun _ _ ↦ g)
  rw [E_const] at e
  exact e

end Waterman.Law
