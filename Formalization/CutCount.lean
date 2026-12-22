module

public import Formalization.Boundary

/-!
# Counting rich rows for fixed parameters

A rich row either lies in the boundary strip, is affected by too few
switches, starts a failed slab, or starts an interval containing many
exceptional positions. The bounds here retain all finite-size terms.
-/

@[expose] public section
noncomputable section
open Real Filter Finset Classical
namespace Waterman.Slab
open Grid

variable {m n s k i t : ℕ} {pr : Prices} {b C g ε : ℝ} {p : Input}

def threshold (m : ℕ) := m*(2*(32*m^4)+1)

theorem many_cases (H : Settings pr k m g (C*t)) (hb : (threshold m:ℝ) < exp (b*t))
    (hp : p ∈ (pair n n).supp) (h : Many b C t i p) :
    strip pr g n k m i p ∨ irregular (m^4) m (C*t) i p ∨
      someFailed m (Fails pr k m g) (C*t) i p ∨ crowded pr g n k i p := by
  have hm := H.mpos
  have he : threshold m < (cuts p i (C*t)).card := Nat.cast_lt.mp (hb.trans_le h)
  obtain ⟨s,hs,hstop⟩ := stop_exists hm (B := m^4) (by positivity) he
  by_cases e : strip pr g n k m i p
  · exact Or.inl e
  right
  obtain ⟨hi,hfit⟩ := strip_inside H hp e
  by_cases hbad : irregular (m^4) m (C*t) i p
  · exact Or.inl hbad
  right
  have hx := not_not.mp (not_or.mp hbad).1
  have hy : ∀ j ∈ cuts p i (C*t), Ordinary p.2 j s := by
    intro j hj
    exact by_contra fun e ↦ hbad (.inr ⟨hi,hx,s,hs,hstop,j,hj,e⟩)
  have hready : Ready p (C*t) m s i := ⟨hi,hx.mono hs,hy,hfit s hstop,hstop⟩
  obtain ⟨z,hz⟩ := hstop.describe
  by_cases ht : Fails pr k m g s (read s (i,z) p)
  · exact Or.inl ⟨s,hs,z,hready,hz,ht⟩
  · exact Or.inr (pass_dense H hs hp hready hz ht)

theorem count_bound (pr : Prices) (hg : 0 < g) :
    ∀ᶠ m : ℕ in atTop, ∀ (n k t : ℕ) (b C : ℝ), Settings pr k m g (C*t) →
      (threshold m:ℝ) < exp (b*t) → 3*geomCost (exponent g/32768)+1 ≤ exponent g*k →
      ∀ _ : Supply k m pr.ρ g,
      rows n 0 (Many b C t) ≤ 2*k+1+(↑(n/m):ℝ)+4*rows n k (abnormal pr g k) +
        (3*n+2)*(1/((↑(m^4):ℝ)+1)) := by
  have hb := exponent_pos hg
  filter_upwards [switches_rare,test_ready pr hg,
    failed_rare (show 0 < exponent g/2048 by positivity)] with m h₁ h₂ h₃ n k t b C H ht hc T
  have hf := h₃ n (C*t) (Fails pr k m g) (h₂ k H.kpos hc T n)
  have hs := h₁ n (C*t)
  have he := rows_le n 0 (fun i _ p hp h ↦ many_cases (i := i) H ht hp h)
  refine he.trans ((rows_union ..).trans ((add_le_add (strip_rows ..)
    ((rows_union ..).trans (add_le_add hs ((rows_union ..).trans
      (add_le_add hf (crowded_rows ..)))))).trans ?_))
  push_cast
  ring_nf
  exact le_rfl

theorem small_division (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ n : ℕ, (↑(n/m):ℝ) ≤ ε*n := by
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_ge_atTop (1/ε))] with m hm n
  have he := (div_le_iff₀ hε).mp (show 1/ε ≤ (m:ℝ) from hm)
  have hd : (↑(n/m):ℝ)*m ≤ n := by exact_mod_cast Nat.div_mul_le_self n m
  linarith only [mul_le_mul_of_nonneg_left hd hε.le,
    mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α := ℝ) (n/m))]

theorem count_small (pr : Prices) (hg : 0 < g) (hε : 0 < ε) (M K : ℕ → ℕ)
    (hM : Tendsto M atTop atTop) (hK : Tendsto K atTop atTop) :
    ∀ᶠ t : ℕ in atTop, ∀ b C : ℝ, Settings pr (K t) (M t) g (C*t) →
      (threshold (M t):ℝ) < exp (b*t) → ∀ _ : Supply (K t) (M t) pr.ρ g,
      ∀ᶠ n : ℕ in atTop, rows n 0 (Many b C t) ≤ ε*n := by
  have hδ : 0 < ε/16 := by positivity
  filter_upwards [hM.eventually (count_bound pr hg),hM.eventually (small_division hδ),
    hM.eventually (eventually_toll hδ),hK.eventually (abnormal_rare pr hg _ hδ),
    hK.eventually (eventually_fees (exponent_pos hg))] with t hb hd ht ha hc b C H h T
  let k := K t
  filter_upwards [ha,(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_ge_atTop ((2*k+1)/(ε/16))),eventually_ge_atTop 1] with n hn he hn'
  have h₁ := (div_le_iff₀ hδ).mp (show (2*k+1)/(ε/16) ≤ (n:ℝ) from he)
  have h₂ : (1:ℝ) ≤ n := by exact_mod_cast hn'
  refine (hb n k t b C H h hc T).trans ?_
  linarith only [hd n,hn,h₁,mul_le_mul_of_nonneg_left ht (show 0 ≤ 3*(n:ℝ)+2 by positivity),
    mul_le_mul_of_nonneg_left h₂ hε.le,hε]

end Waterman.Slab
