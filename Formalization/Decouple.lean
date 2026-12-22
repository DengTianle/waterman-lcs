module

public import Formalization.Transport

/-!
# Decoupling Y from the block lengths (25)

We pay for the length list by comparing its pooled law to a geometric
distribution. The fresh Y word is independent of X and the entire list
jointly, which is needed before drawing the selection coins.
-/

@[expose] public section
noncomputable section
open Filter Real List
namespace Waterman

variable {α β : Type} {m n q B : ℕ} {ε r : ℝ}

theorem decouple (μ : Law α) (f : α → β) (g : α → Word) (h : ∀ x ∈ μ.supp, (g x).length = n)
    (s : ℝ) :
    ∃ k : α → Law Word, (μ.bind (fun x ↦ (k x).map (f x,·))) = (μ.map f).prod (U n) ∧
      s*μ.E (fun x ↦ (k x).E (ham (g x))) ≤ (n*log 2 - (μ.map (fun x ↦ (f x,g x))).H +
        (μ.map f).H) + s^2*n/8 := by
  let Q := μ.map f
  let P := fun y ↦ (μ.fiber f y).map g
  have hl (y : β) (hy : y ∈ Q.supp) : (P y).Count n := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := (Law.mem_map _).mp hz
    exact h x ((Law.mem_fiber hy).mp hx).1
  have aux (y : β) : ∃ k : Word → Law Word, y ∈ Q.supp → (P y).bind k = U n ∧
      s*(P y).E (fun z ↦ (k z).E (ham z)) ≤ n*log 2 - (P y).H + s^2*n/8 := by
    by_cases hy : y ∈ Q.supp
    · obtain ⟨k,hk⟩ := (transport (hl y hy) s).kernel
      exact ⟨k,fun _ ↦ hk⟩
    · exact ⟨fun _ ↦ U n,fun e ↦ (hy e).elim⟩
  choose k hk using aux
  refine ⟨fun x ↦ k (f x) (g x),?_,?_⟩
  · ext F
    rw [Law.E_bind,Law.E_prod]
    refine Eq.trans (μ.disintegrate f (fun y x ↦ (k y (g x)).E (fun z ↦ F (y,z)))).symm ?_
    apply Law.E_congr
    intro y hy
    exact Law.E_bind_eq (hk y hy).1 (fun z ↦ F (y,z))
  · have he := Q.E_le (fun y hy ↦ (hk y hy).2)
    rw [Law.mul_E,Law.E_add,Law.E_sub,Law.E_const,Law.E_const] at he
    have ht : Q.E (fun y ↦ (P y).E (fun z ↦ (k y z).E (ham z))) =
        μ.E (fun x ↦ (k (f x) (g x)).E (ham (g x))) :=
      μ.disintegrate f (fun y x ↦ (k y (g x)).E (ham (g x)))
    rw [ht] at he
    rw [Law.H_stat]
    change _ ≤ (n*log 2 - (Q.H + Q.E (fun y ↦ (P y).H)) + Q.H) + _
    linarith

theorem entropy_sizes (hε : 0 < ε) :
    ∀ᶠ B : ℕ in atTop, ∀ q m : ℕ, 0 < q → m ≤ 2*(B*q) →
      ((pair m (B*q)).map (splitSizes B q)).H ≤ ε*(↑(B*q):ℝ) := by
  have hr : 0 < ε/4 := by positivity
  filter_upwards [eventually_absorb (geomCost (ε/4)) (show 0 < ε/2 by positivity)]
    with B hB q m hq hm
  let P := (pair m (B*q)).map (splitSizes B q)
  have hp : P.Count q := by
    intro ns hns
    obtain ⟨p,hp,rfl⟩ := (Law.mem_map _).mp hns
    exact (splitSizes_spec hq (mem_pair.mp hp).2).1
  have he : q*P.pool.E (fun a ↦ (a:ℝ)) = m := by
    rw [hp.E_pool]
    change ((pair m (B*q)).map _).E _ = _
    rw [Law.E_map,← (pair m (B*q)).E_const (m:ℝ)]
    apply Law.E_congr
    intro p hp'
    obtain ⟨hx,hy⟩ := mem_pair.mp hp'
    rw [← Nat.cast_list_sum,(splitSizes_spec hq hy).2,hx]
  refine (hp.H_pool hq).trans ((mul_le_mul_of_nonneg_left (H_nat P.pool hr)
    (Nat.cast_nonneg _)).trans ?_)
  have hv : (m:ℝ) ≤ 2*(↑(B*q):ℝ) := by exact_mod_cast hm
  push_cast at hv ⊢
  linarith only [mul_le_mul_of_nonneg_right hB (Nat.cast_nonneg (α := ℝ) q),
    mul_le_mul_of_nonneg_left hv hε.le,congrArg (ε * ·) he]

def layout (B q : ℕ) (p : Input) := (p.1, splitSizes B q p)

structure FreshY (m B q : ℕ) (k : Input → Law Word) (ε : ℝ) : Prop where
  indep : ((pair m (B*q)).bind fun p ↦ (k p).map (layout B q p,·)) =
    ((pair m (B*q)).map (layout B q)).prod (U (B*q))
  cost : (pair m (B*q)).E (fun p ↦ (k p).E (ham p.2)) ≤ ε*(↑(B*q):ℝ)

theorem FreshY.length {k : Input → Law Word} (h : FreshY m B q k ε) {p : Input}
    (hp : p ∈ (pair m (B*q)).supp) {y : Word} (hy : y ∈ (k p).supp) : y.length = B*q := by
  have ht : (layout B q p,y) ∈ (((pair m (B*q)).map (layout B q)).prod (U (B*q))).supp := by
    rw [← h.indep]
    exact (Law.mem_bind _).mpr ⟨_,hp,Law.map_mem hy _⟩
  exact mem_U.mp ((Law.mem_prod _ _).mp ht).2

theorem FreshY.E {k : Input → Law Word} (h : FreshY m B q k ε)
    (f : Word × List ℕ → Word → ℝ) :
    (pair m (B*q)).E (fun p ↦ (k p).E (f (layout B q p))) =
    (pair m (B*q)).E (fun p ↦ (U (B*q)).E (f (layout B q p))) :=
  by
    have he := congrArg (fun Q : Law ((Word × List ℕ) × Word) ↦ Q.E (fun x ↦ f x.1 x.2)) h.indep
    simpa only [Law.E_bind,Law.E_map,Law.E_prod] using he

theorem FreshY.exists_of_pos (hε : 0 < ε) :
    ∀ᶠ B : ℕ in atTop, ∀ q m : ℕ, 0 < q → m ≤ 2*(B*q) →
      ∃ k : Input → Law Word, FreshY m B q k ε := by
  filter_upwards [entropy_sizes (by positivity : 0 < ε^2/2)] with B hB q m hq hm
  let μ := pair m (B*q)
  obtain ⟨k,hk,he⟩ := decouple μ (layout B q) Prod.snd
    (fun _ hp ↦ (mem_pair.mp hp).2) ε
  refine ⟨k,hk,le_of_mul_le_mul_left (he.trans ?_) hε⟩
  have heq : (μ.map (fun p ↦ (layout B q p,p.2))).H = μ.H :=
    μ.H_map_eq _ (fun z ↦ (z.1.1,z.2)) (fun _ _ ↦ rfl)
  have hf : (μ.map (layout B q)).H ≤ (U m).H + (μ.map (splitSizes B q)).H := by
    have hh := (μ.map (layout B q)).H_subadd
    rw [Law.map_map,Law.map_map] at hh
    change _ ≤ (μ.map Prod.fst).H + (μ.map (splitSizes B q)).H at hh
    rwa [show μ.map Prod.fst = U m from Law.fst_prod ..] at hh
  have hh : μ.H = (U m).H + (↑(B*q):ℝ)*log 2 := by rw [← H_U (B*q)]; exact Law.H_prod ..
  have hs : (μ.map (splitSizes B q)).H ≤ ε^2/2*(↑(B*q):ℝ) := hB q m hq hm
  rw [heq,hh]
  linarith only [hf,hs,show 0 ≤ ε^2*(↑(B*q):ℝ) by positivity]

end Waterman
