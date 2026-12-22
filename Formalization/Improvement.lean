module

public import Formalization.SlabTest
public import Formalization.Prices

/-!
# A fresh improvement forces an exceptional start

Compare the same fresh word against every surviving lane. If the
conditional mean is small, the upper tail of the resampled whole score
is too small to allow the coverage guarantee.
-/

@[expose] public section
noncomputable section
open Real Filter Finset Classical
namespace Waterman.Slab
open Grid

variable {m k i : ℕ} {pr : Prices} {g u : ℝ} {p : Input} {y w : Word}
  {Y : Bundle m} {v : Widths m}

def abnormal (pr : Prices) (g : ℝ) (k i : ℕ) (p : Input) :=
  ¬Priced k (pr.h k) (pr.l k) pr.ρ pr.τ i p ∨ L p.1 p.2 + g*k < B p i k k

theorem abnormal_rare (pr : Prices) (hg : 0 < g) : Rare (abnormal pr g) :=
  pr.regular.union (center_rare hg)

structure Settings (pr : Prices) (k m : ℕ) (g u : ℝ) : Prop where
  gpos : 0 < g
  gtau : g ≤ pr.τ
  kpos : 0 < k
  mpos : 0 < m
  deficit : u ≤ g*k/2
  scale : 4*k ≤ m^4
  tail : exp (-(g^2*k)) < 1/32

theorem Settings.budget (H : Settings pr k m g u) : g*k/2 ≤ pr.τ*k := by
  have : 0 < g := H.gpos
  linarith [mul_le_mul_of_nonneg_right H.gtau (Nat.cast_nonneg (α := ℝ) k),
    show 0 ≤ g*k by positivity]

theorem Settings.band (H : Settings pr k m g u) (he : ¬abnormal pr g k i p)
    (hs : Segment p i k u y) (hf : Fine pr k g (win p.1 i k) y) :
    Band pr.ρ y.length k := by
  have hp := not_not.mp (not_or.mp he).1
  have hk := H.kpos
  have ht := pr.tau_pos
  have h := hp.interior (by positivity) (H.deficit.trans H.budget) hs
    (hf.short.trans (add_le_add_right H.budget _)) (hf.long.trans (add_le_add_right H.budget _))
  exact ⟨h.1.le,h.2.le⟩

theorem Settings.improvement (H : Settings pr k m g u) (hs : Segment p i k u y)
    (hf : Fine pr k g (win p.1 i k) y) (hw : M k y.length + 3*g*k ≤ L w y) :
    L p.1 p.2 + 2*g*k ≤ L (splice p.1 i k w) p.2 := by
  obtain ⟨a,b,he,hs⟩ := hs
  have ht := L_append_three (p.1.take i) w (p.1.drop (i+k)) a y b
  rw [← he] at ht
  unfold splice
  linarith only [H.deficit,hs,hf.old,hw,ht]

theorem improvement_tail (hg : 0 < g) (he : ¬abnormal pr g k i p) :
    (U k).P (fun w ↦ L p.1 p.2 + 2*g*k ≤ L (splice p.1 i k w) p.2) ≤
      exp (-(g^2*k)) := by
  have hb := le_of_not_gt (not_or.mp he).2
  have ht := (bitLip_sandwich k (p.1.take i) (p.1.drop (i+k)) p.2).unit.upper
    (s := 2*g) (by positivity) (g*k)
  refine le_trans ((U k).P_le ?_) (ht.trans (exp_le_exp.mpr ?_))
  · intro w _ h
    change B p i k k + g*k ≤ L (splice p.1 i k w) p.2
    linarith
  · linarith [show 0 ≤ g^2*k by positivity]

def faulty (pr : Prices) (k : ℕ) (g : ℝ) (x : Word) (Y : Bundle m) (a : Fin m) :=
  ¬Fine pr k g x (Y a)

theorem row_alternative (H : Settings pr k m g u) (hs : ∀ a, Segment p i k u (Y a))
    (hv : ∀ a, (Y a).length = v a) :
    abnormal pr g k i p ∨ Miss k pr.ρ g v Y ∨
      (m:ℝ)/32 < ∑ a, ind (faulty pr k g (win p.1 i k) Y a) := by
  by_cases he : abnormal pr g k i p
  · exact Or.inl he
  right
  let I := faulty pr k g (win p.1 i k) Y
  have hf (a : Fin m) (ha : ¬I a) : Fine pr k g (win p.1 i k) (Y a) := not_not.mp ha
  by_cases hI : ∑ a, ind (I a) ≤ (m:ℝ)/32
  · left
    constructor
    · have hall : (m:ℝ) ≤ ∑ a, (ind (I a)+ind (Band pr.ρ (v a) k)) := by
        rw [show (m:ℝ) = ∑ _ : Fin m, (1:ℝ) by simp]
        apply sum_le_sum
        intro a _
        by_cases ha : I a
        · rw [ind_of_true ha]; exact le_add_of_nonneg_right (ind_nonneg _)
        · rw [← hv a,ind_of_true (H.band he (hs a) (hf a ha))]
          exact le_add_of_nonneg_left (ind_nonneg _)
      rw [sum_add_distrib] at hall
      unfold Eligible
      linarith [Nat.cast_nonneg (α := ℝ) m]
    · intro hc
      have ht := improvement_tail H.gpos he
      refine (not_le.mpr H.tail) ((hc I hI).trans ((Law.P_le _ ?_).trans ht))
      rintro w _ ⟨a,ha,_,hw⟩
      exact H.improvement (hs a) (hf a ha) (by rwa [hv a])
  · exact Or.inr (not_le.mp hI)

end Waterman.Slab
