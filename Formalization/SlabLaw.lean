module

public import Formalization.Failed
public import Formalization.Draw

/-!
# The law of one deterministic slab

Replace the windows one at a time. An observable of disjoint windows
stays fixed at every replacement. This supplies the independence required
in the generating sum without conditioning on a choice of locations.
-/

@[expose] public section
noncomputable section
open Real Finset List
namespace Waterman

variable {m s n k i j : ℕ} {x w : Word} {c : ℝ}

theorem win_away (hi : i+k ≤ x.length) (hw : w.length = k) (hj : k ≤ gapN i j) :
    win (splice x i k w) j k = win x j k := by
  unfold gapN at hj
  by_cases h : j+k ≤ i
  · exact win_splice_before h (by omega)
  have he : (x.take i ++ w).length = i+k := by simp [hw,show i ≤ x.length by omega]
  rw [splice,win_after (he.trans_le (by omega)),he,win,drop_drop,Nat.add_sub_of_le (by omega)]
  rfl

theorem win_reset (hi : i+k ≤ x.length) (hw : w.length = k) :
    win (splice x i k w) i k = w :=
  win_eq _ _ _ (length_take_of_le (by omega)) hw

theorem E_reset (hi : i+k ≤ n) (f : Word → Word → ℝ)
    (hf : ∀ x : Word, x.length = n → ∀ w : Word, w.length = k →
      f w (splice x i k w) = f w x) :
    (U n).E (fun x ↦ f (win x i k) x) = (U k).E fun w ↦ (U n).E fun x ↦ f w x := by
  rw [← E_resample hi, Law.comm]
  apply Law.E_congr
  intro w hw
  apply Law.E_congr
  intro x hx
  rw [win_reset (by rwa [mem_U.mp hx]) (mem_U.mp hw),hf x (mem_U.mp hx) w (mem_U.mp hw)]

theorem E_disjoint_windows (j : Widths m) (hk : ∀ a, j a+k ≤ n)
    (hs : ∀ a b, a ≠ b → k ≤ gapN (j a) (j b))
    (f : Bundle m → ℝ) (F : Word → ℝ)
    (hf : ∀ a (x w : Word), x.length = n → w.length = k → F (splice x (j a) k w) = F x) :
    (U n).E (fun x ↦ f (fun a ↦ win x (j a) k) * F x) =
      (draw (fun _ : Fin m ↦ k)).E f * (U n).E F := by
  induction m with
  | zero =>
    have he (x : Word) : (fun a ↦ win x (j a) k) = (fun _ : Fin 0 ↦ ([] : Word)) :=
      Subsingleton.elim ..
    simp only [he,Law.mul_E,E_draw_zero]
  | succ m ih =>
    let g := fun (w x : Word) ↦ f (prepend w (fun a ↦ win x (j a.succ) k)) * F x
    have h : ∀ x : Word, x.length = n → ∀ w : Word, w.length = k →
        g w (splice x (j 0) k w) = g w x := by
      intro x hx w hw
      unfold g
      rw [hf 0 x w hx hw]
      congr 3
      exact funext fun a ↦ win_away (by rw [hx]; exact hk 0) hw
        (hs _ _ (Fin.succ_ne_zero a).symm)
    have he (x : Word) : f (fun a ↦ win x (j a) k) * F x = g (win x (j 0) k) x := by
      rw [← prepend_eta (fun a ↦ win x (j a) k)]
    simp only [he]
    rw [E_reset (hk 0) g h,E_draw_succ,← Law.E_mul]
    apply Law.E_congr
    intro w _
    exact ih (fun a ↦ j a.succ) (fun a ↦ hk a.succ)
      (fun a b ne ↦ hs _ _ (fun e ↦ ne (Fin.succ_injective _ e)))
      (fun y ↦ f (prepend w y)) (fun a ↦ hf a.succ)

namespace Slab
variable {D : Data m → Prop}

def sample (s : ℕ) (m : ℕ) := (U s).prod (draw (fun _ : Fin m ↦ 8*s))

theorem E_read {v : Place m} (hv : Fits n s v) (f : Data m → ℝ) (F : Input → ℝ)
    (hF : Uses s (Away s v) F) :
    (pair n n).E (fun p ↦ f (read s v p) * F p) = (sample s m).E f * (pair n n).E F := by
  let g := fun w x ↦ (U n).E fun y ↦ f (w,fun a ↦ win y (v.2.1 a) (8*s)) * F (x,y)
  have h : ∀ x : Word, x.length = n → ∀ w : Word, w.length = s →
      g w (splice x v.1 s w) = g w x := by
    intro x hx w hw
    apply Law.E_congr
    intro y _
    congr 1
    apply hF
    intro z hz
    exact Prod.ext (win_away (hv.x.trans_eq hx.symm) hw hz.1) rfl
  change (U n).E (fun x ↦ g (win x v.1 s) x) = _
  rw [E_reset hv.x g h,sample,Law.E_prod,← Law.E_mul]
  apply Law.E_congr
  intro w _
  rw [E_pair,← Law.mul_E]
  apply Law.E_congr
  intro x _
  refine E_disjoint_windows _ hv.y hv.apart (fun z ↦ f (w,z)) (fun y ↦ F (x,y)) ?_
  intro a y b hy hb
  apply hF
  intro z hz
  exact Prod.ext rfl (funext fun i ↦ win_away ((hv.y a).trans_eq hy.symm) hb (hz.2 a i))

theorem testBound (h : (sample s m).P D ≤ exp (-(c*s))) (n : ℕ) : TestBound n s D c := by
  intro w hw F hF hu
  rw [E_read hw (fun v ↦ ind (D v)) F hu]
  exact mul_le_mul_of_nonneg_right h (Law.E_nonneg _ hF)

end Slab
end Waterman
