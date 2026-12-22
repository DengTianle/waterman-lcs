module

public import Formalization.Entropy

/-!
# A channel on each item of a list

The input list can have arbitrary dependencies. Against i.i.d. copies of
its pooled law the relative entropy is exactly the difference between
the sum of the pooled entropies and the entropy of the entire list.
-/

@[expose] public section
noncomputable section
open Real List
namespace Waterman.Law

variable {α β γ : Type} {q n : ℕ} {x : α} {A : List α} {μ ν : Law α} {P : Law (List α)}

theorem nonempty_fin (h : 0 < n) : (Finset.univ : Finset (Fin n)).Nonempty :=
  ⟨⟨0,h⟩,Finset.mem_univ _⟩

def pick [Inhabited α] (A : List α) : Law α :=
  if h : 0 < A.length then
    (uniform Finset.univ (nonempty_fin h)).map A.get
  else point default

theorem E_pick [Inhabited α] (A : List α) (f : α → ℝ) :
    (A.length:ℝ) * (pick A).E f = (A.map f).sum := by
  by_cases h : 0 < A.length
  · rw [pick,dite_eq_left h,E_map,E_uniform,Finset.card_univ,Fintype.card_fin,
      ← mul_assoc,mul_inv_cancel₀ (Nat.cast_pos.mpr h).ne',one_mul]
    simpa only [← map_ofFn,ofFn_get,Function.comp_apply] using
      (sum_ofFn (f := f ∘ A.get)).symm
  · simp [show A = [] from eq_nil_of_length_eq_zero (by omega)]

theorem mem_pick [Inhabited α] (h : 0 < A.length) :
    x ∈ (pick A).supp ↔ x ∈ A := by
  rw [pick,dite_eq_left h]
  simp [mem_iff_get]

def pool [Inhabited α] (P : Law (List α)) := P.bind pick

def Count (P : Law (List α)) (q : ℕ) : Prop := ∀ A ∈ P.supp, A.length = q

theorem Count.E_pool [Inhabited α] (h : P.Count q) (f : α → ℝ) :
    (q:ℝ) * P.pool.E f = P.E (fun A ↦ (A.map f).sum) := by
  rw [pool,E_bind,← mul_E]
  exact E_congr _ fun A hA ↦ by rw [← h A hA,E_pick]

theorem Count.mem_pool [Inhabited α] (h : P.Count q) (hq : 0 < q) :
    x ∈ P.pool.supp ↔ ∃ A ∈ P.supp, x ∈ A := by
  rw [pool,mem_bind]
  apply exists_congr
  intro A
  apply and_congr_right
  intro hA
  exact mem_pick (by rwa [h A hA])

/-- Push the items through independent copies of the same randomized channel. -/
def each (k : α → Law β) : List α → Law (List β)
  | [] => point []
  | x::A => (k x).bind (fun y ↦ (each k A).map (y :: ·))

@[simp] theorem E_each_cons (k : α → Law β) (x : α) (A : List α) (f : List β → ℝ) :
    (each k (x::A)).E f = (k x).E (fun y ↦ (each k A).E (fun B ↦ f (y::B))) := rfl

theorem count_each (k : α → Law β) (A : List α) : (each k A).Count A.length := by
  induction A with
  | nil => simp [Count,each]
  | cons x A ih =>
    intro B hB
    rw [each,mem_bind] at hB
    obtain ⟨y,_,hB⟩ := hB
    obtain ⟨B,ht,rfl⟩ := (mem_map _).mp hB
    simp [ih B ht]

theorem Count.each (h : P.Count q) (k : α → Law β) : (P.bind (Law.each k)).Count q := by
  intro B hB
  obtain ⟨A,hA,hB⟩ := (mem_bind _).mp hB
  exact (count_each k A B hB).trans (h A hA)

theorem each_sum (k : α → Law β) (A : List α) (f : β → ℝ) :
    (each k A).E (fun B ↦ (B.map f).sum) = (A.map (fun x ↦ (k x).E f)).sum := by
  induction A with
  | nil => simp [each]
  | cons x A ih => simp only [E_each_cons,map_cons,sum_cons,E_add,E_const,ih]

theorem Count.pool_each [Inhabited α] [Inhabited β] (h : P.Count q) (hq : 0 < q)
    (k : α → Law β) : (P.bind (Law.each k)).pool = P.pool.bind k := by
  ext f
  apply mul_left_cancel₀ (Nat.cast_pos (α := ℝ) |>.mpr hq).ne'
  rw [(h.each k).E_pool,E_bind,E_bind,h.E_pool]
  simp only [each_sum]

def iid (μ : Law α) : ℕ → Law (List α)
  | 0 => point []
  | n+1 => μ.bind (fun x ↦ (iid μ n).map (x :: ·))

@[simp] theorem E_iid_succ (μ : Law α) (n : ℕ) (f : List α → ℝ) :
    (μ.iid (n+1)).E f = μ.E (fun x ↦ (μ.iid n).E fun A ↦ f (x::A)) := rfl

@[simp] theorem mem_iid : A ∈ (μ.iid n).supp ↔ A.length = n ∧ ∀ x ∈ A, x ∈ μ.supp := by
  induction n generalizing A with
  | zero => simp [iid]; aesop
  | succ n ih =>
    cases A with
    | nil => simp [iid]
    | cons x A =>
      rw [iid,mem_bind]
      simp only [mem_map,ih,cons.injEq,length_cons,Nat.succ.injEq,forall_mem_cons]
      aesop

theorem count_iid (μ : Law α) (n : ℕ) : (μ.iid n).Count n := fun _ h ↦ (mem_iid.mp h).1

theorem mass_iid_cons (μ : Law α) (n : ℕ) (x : α) (A : List α) :
    (μ.iid (n+1)).mass (x::A) = μ.mass x * (μ.iid n).mass A := by
  simp only [mass,P,E_iid_succ,cons.injEq,ind_and,mul_E,E_mul]

theorem log_iid (h : A ∈ (μ.iid n).supp) :
    log ((μ.iid n).mass A) = (A.map (fun x ↦ log (μ.mass x))).sum := by
  induction n generalizing A with
  | zero =>
    have e := (mem_iid.mp h).1
    simp [eq_nil_of_length_eq_zero e,iid,mass,P]
  | succ n ih =>
    cases A with
    | nil => simp at h
    | cons x A =>
      obtain ⟨hl,hm⟩ := mem_iid.mp h
      have hx := (mem_supp _).mp (hm x mem_cons_self)
      have ht : A ∈ (μ.iid n).supp := mem_iid.mpr ⟨Nat.succ.inj hl,
        fun y hy ↦ hm y (mem_cons_of_mem _ hy)⟩
      rw [mass_iid_cons,log_mul hx.ne' ((mem_supp _).mp ht).ne',ih ht,map_cons,sum_cons]

theorem iid_each (μ : Law α) (k : α → Law β) (n : ℕ) :
    (μ.iid n).bind (each k) = (μ.bind k).iid n := by
  induction n with
  | zero => ext; rfl
  | succ n ih =>
    ext f
    rw [E_bind,E_iid_succ,E_iid_succ,E_bind,← ih]
    apply E_congr
    intro x _
    simp only [E_each_cons,E_bind]
    exact Law.comm ..

theorem iid_sum (μ : Law α) (f : α → ℝ) (n : ℕ) :
    (μ.iid n).E (fun A ↦ (A.map f).sum) = n * μ.E f := by
  induction n with
  | zero => simp [iid]
  | succ n ih =>
    simp only [E_iid_succ,map_cons,sum_cons,E_add,E_const,ih,Nat.cast_succ]; ring

theorem Count.AC_pool [Inhabited α] (h : P.Count q) (hq : 0 < q) : AC P (P.pool.iid q) :=
  fun A hA ↦ mem_iid.mpr ⟨h _ hA,fun _ hx ↦ (h.mem_pool hq).mpr ⟨A,hA,hx⟩⟩

theorem Count.KL_pool [Inhabited α] (h : P.Count q) (hq : 0 < q) :
    P.KL (P.pool.iid q) = q * P.pool.H - P.H := by
  rw [KL_eq,E_congr P (fun _ hA ↦ log_iid (h.AC_pool hq hA)),← h.E_pool,H,H]
  ring

theorem Count.H_pool [Inhabited α] (h : P.Count q) (hq : 0 < q) :
    P.H ≤ q * P.pool.H := by
  have e := (h.AC_pool hq).KL_nonneg
  rwa [h.KL_pool hq,sub_nonneg] at e

theorem Count.H_each [Inhabited α] [Inhabited β] (h : P.Count q) (hq : 0 < q)
    (k : α → Law β) :
    q * (P.pool.bind k).H - (P.bind (Law.each k)).H ≤ q * P.pool.H - P.H := by
  have e := (h.AC_pool hq).KL_kernel_le (Law.each k)
  rw [h.KL_pool hq,iid_each,← h.pool_each hq k,(h.each k).KL_pool hq,
    h.pool_each hq k] at e
  exact e

end Waterman.Law
