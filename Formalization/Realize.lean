module

public import Formalization.Improvement

/-!
# The assignments realized by the selected routes

In physical coordinates the endpoint functions take values in the
actual lane windows. They need not obey any independence property.
-/

@[expose] public section
noncomputable section
open Real Finset Classical
namespace Waterman.Slab
open Grid

variable {m k s i j : ℕ} {pr : Prices} {g u : ℝ} {p : Input}
  {z : Tag m} {f : ℕ → Widths m}

structure Realizes (p : Input) (u : ℝ) (s i : ℕ) (z : Tag m) (f : ℕ → Widths m) : Prop where
  path : ∀ a, Route p i (z.1 a) s u (fun h ↦ f h a)
  fit : ∀ a, z.1 a + 8*s ≤ p.2.length

theorem realization (h : Ready p u m s i) (hz : Describes p u s i z) :
    ∃ f, Realizes p u s i z f := by
  choose r hr using fun a ↦ route_exists (hz.lane a) h.room (h.y _ (hz.lane a))
  exact ⟨fun j a ↦ r a j,hr,hz.fit⟩

theorem Realizes.admissible (h : Realizes p u s i z f) : Admissible s f :=
  ⟨fun _ _ e a ↦ (h.path a).mono e,fun a ↦ (h.path a).bound s le_rfl⟩

theorem read_X (hj : j+k ≤ s) :
    (row (read s (i,z) p) f j k).1 = win p.1 (i+j) k :=
  win_nested hj i

theorem Realizes.read_Y (h : Realizes p u s i z f) (hj : j+k ≤ s) (a : Fin m) :
    (row (read s (i,z) p) f j k).2 a =
      win p.2 (z.1 a+f j a) (f (j+k) a-f j a) := by
  have hm : f j a ≤ f (j+k) a := (h.path a).mono (by omega)
  have hb : f (j+k) a ≤ 8*s := (h.path a).bound _ hj
  exact win_nested (i := f j a) (k := f (j+k) a-f j a) (s := 8*s) (by omega) _

theorem Realizes.segment (h : Realizes p u s i z f) (hj : j+k ≤ s) (hk : 0 < k) (a : Fin m) :
    Segment p (i+j) k u ((row (read s (i,z) p) f j k).2 a) := by
  rw [h.read_Y hj]
  exact (h.path a).segment j k hk hj

theorem Realizes.length (h : Realizes p u s i z f) (hj : j+k ≤ s) (a : Fin m) :
    ((row (read s (i,z) p) f j k).2 a).length = Grid.lengths f j k a := by
  rw [h.read_Y hj,len_win]
  have hb : f (j+k) a ≤ 8*s := (h.path a).bound _ hj
  have ht := h.fit a
  have hm : f j a ≤ f (j+k) a := (h.path a).mono (by omega)
  exact min_eq_left (by omega)

def singleLane (f : ℕ → Widths m) (a : Fin m) (j : ℕ) : Widths 1 := fun _ ↦ f j a

theorem Realizes.single (h : Realizes p u s i z f) (a : Fin m) :
    Admissible s (singleLane f a) :=
  ⟨fun _ _ e _ ↦ (h.path a).mono e,fun _ ↦ (h.path a).bound s le_rfl⟩

theorem hit_old (hj : j+k ≤ s) (pr : Prices) (g : ℝ) (a : Fin m) :
    hit k (old pr k g) (lone (read s (i,z) p) a) (singleLane f a) j =
    faulty pr k g (win p.1 (i+j) k) (row (read s (i,z) p) f j k).2 a := by
  rw [← read_X (p := p) (z := z) (f := f) hj]
  rfl

theorem Realizes.tally (h : Realizes p u s i z f) (H : Settings pr k m g u) (hj : j+k ≤ s) :
    (m:ℝ) ≤ (ind (abnormal pr g k (i+j) p) +
        ind (hit k (Grid.new k pr.ρ g m) (read s (i,z) p) f j))*m +
      32*∑ a, ind (hit k (old pr k g) (lone (read s (i,z) p) a) (singleLane f a) j) := by
  simp only [hit_old hj]
  let Y := (row (read s (i,z) p) f j k).2
  let N := hit k (Grid.new k pr.ρ g m) (read s (i,z) p) f j
  let A := abnormal pr g k (i+j) p
  let R := ∑ a, ind (faulty pr k g (win p.1 (i+j) k) Y a)
  have hh : 0 ≤ R := sum_nonneg fun _ _ ↦ ind_nonneg _
  have ha := ind_nonneg A
  have hn := ind_nonneg N
  have hm := Nat.cast_nonneg (α := ℝ) m
  change (m:ℝ) ≤ (ind A+ind N)*m + 32*R
  have ht : A ∨ N ∨ (m:ℝ)/32 < R :=
    row_alternative H (h.segment hj H.kpos) (h.length hj)
  rcases ht with e|e|e
  · rw [ind_of_true e]; nlinarith
  · rw [ind_of_true e]; nlinarith
  · nlinarith [mul_nonneg (add_nonneg ha hn) hm]

end Waterman.Slab
