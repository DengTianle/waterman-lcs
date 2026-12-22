module

public import Formalization.Along

/-!
# Unmatched letters on a typical optimal segment

We telescope the ordinate and the score over *all* starts. This gives the
offset-averaged use of (7)–(8) needed to compare insertions near the square.
-/

@[expose] public section
noncomputable section
open Real Filter Finset
namespace Waterman

variable {k m n i v : ℕ} {ρ ε σ u : ℝ} {p : Input}

theorem shift_sum (f : ℕ → ℝ) (n k : ℕ) :
    ∑ i ∈ range n, (f (i+k)-f i) = ∑ i ∈ range k, (f (n+i)-f i) := by
  have h := sum_range_add f k n
  rw [Nat.add_comm k n, sum_range_add] at h
  simp only [sum_sub_distrib, Nat.add_comm _ k]
  linarith

theorem sum_piece_le (p : Input) (k : ℕ) :
    ∑ i ∈ starts p.1.length k, ((piece p i k).length:ℝ) ≤ k*p.2.length := by
  simp only [starts, piece_length, Nat.cast_sub (J_mono p (Nat.le_add_right _ _))]
  rw [shift_sum (fun i ↦ (J p i:ℝ))]
  refine (sum_le_card_nsmul _ _ (p.2.length:ℝ) (fun i _ ↦ ?_)).trans_eq (by simp)
  exact (sub_le_self _ (Nat.cast_nonneg _)).trans (Nat.cast_le.mpr (J_le ..))

theorem sum_score_ge (p : Input) (k : ℕ) :
    (k:ℝ)*(L p.1 p.2 - 2*k) ≤ ∑ i ∈ starts p.1.length k, blockScore p i k := by
  have e : ∑ i ∈ starts p.1.length k, blockScore p i k =
      ∑ i ∈ range (p.1.length+1-k), (height p (i+k)-height p i) := by
    apply sum_congr rfl
    intro i hi
    have h : i+k ≤ p.1.length := by simp at hi; omega
    linarith [blockScore_eq h]
  rw [e,shift_sum,← nsmul_eq_mul]
  conv_lhs => lhs; rw [← card_range k]
  rw [← sum_const]
  apply sum_le_sum
  intro i hi
  have hi' : (i:ℝ) ≤ k := Nat.cast_le.mpr (mem_range.mp hi).le
  have h₁ : (↑(p.1.length - (p.1.length+1-k+i)):ℝ) ≤ k := by
    exact_mod_cast (show p.1.length - (p.1.length+1-k+i) ≤ k by omega)
  linarith [height_lower p (p.1.length+1-k+i), height_le p i]

theorem interior_embedding (hr : 0 < ρ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ k v : ℕ, (1/2+ρ)*k ≤ (v:ℝ) → (v:ℝ) ≤ (2-ρ)*k →
      M k v + δ*k ≤ min (k:ℝ) v := by
  obtain ⟨d,hd,h⟩ := embedding_gap (by positivity : 0 < ρ/4)
  refine ⟨d/2, by positivity, ?_⟩
  intro k v hv hv'
  have h₀ : 0 ≤ ρ*k := by positivity
  have hvk : (v:ℝ) ≤ 2*k := by linarith
  have hkv : (k:ℝ) ≤ 2*v := by linarith
  have h₁ := h k v (by linarith) (by exact_mod_cast hvk)
  have h₂ := h v k (by linarith [mul_le_mul_of_nonneg_left hvk hr.le])
    (by exact_mod_cast hkv)
  rw [M_comm v k] at h₂
  exact le_min (by linarith [mul_le_mul_of_nonneg_left hkv hd.le])
    (by linarith [mul_nonneg hd.le (Nat.cast_nonneg (α := ℝ) k)])

theorem plane_separation :
    ∃ σ : ℝ, 0 < σ ∧ σ ≤ 1 ∧ ∀ k v : ℕ,
      min (k:ℝ) v + σ*k ≤ gamma/2*(k+v) ∨ M k v + 2*σ*k ≤ min (k:ℝ) v := by
  obtain ⟨δ,hδ,hg⟩ := interior_embedding (show (0:ℝ) < 1/10000 by norm_num)
  let σ := min (δ/2) (1/10000)
  have hσ : σ ≤ 1/10000 := min_le_right ..
  refine ⟨σ, by unfold σ; positivity, by linarith, ?_⟩
  intro k v
  have he := mul_le_mul_of_nonneg_right gamma_lower (show 0 ≤ (k:ℝ)+v by positivity)
  have h₁ := mul_le_mul_of_nonneg_right hσ (Nat.cast_nonneg (α := ℝ) k)
  by_cases h : (1/2+1/10000)*k ≤ (v:ℝ)
  · by_cases h' : (v:ℝ) ≤ (2-1/10000)*k
    · right
      have h₂ := mul_le_mul_of_nonneg_right (show σ ≤ δ/2 from min_le_left ..)
        (Nat.cast_nonneg (α := ℝ) k)
      linarith [hg k v h h']
    · left
      linarith [min_le_left (k:ℝ) v, Nat.cast_nonneg (α := ℝ) k]
  · left
    linarith [min_le_right (k:ℝ) v, Nat.cast_nonneg (α := ℝ) v, Nat.cast_nonneg (α := ℝ) k]

def Tight (σ : ℝ) (k i : ℕ) (p : Input) : Prop :=
  min (k:ℝ) (piece p i k).length < blockScore p i k + σ*k

theorem tight_charge (hs : ∀ k v : ℕ,
    min (k:ℝ) v + σ*k ≤ gamma/2*(k+v) ∨ M k v + 2*σ*k ≤ min (k:ℝ) v)
    (p : Input) (i k : ℕ) (hu : 0 ≤ u) (he : blockScore p i k ≤ M k (piece p i k).length + u) :
    σ*k * ind (Tight σ k i p) ≤
      gamma/2*(k+(piece p i k).length:ℝ) - blockScore p i k + 2*u := by
  have hm := M_plane k (piece p i k).length
  by_cases h : Tight σ k i p
  · rw [ind_of_true h,mul_one]
    unfold Tight at h
    rcases hs k (piece p i k).length with h'|h'
    · have hl := le_min (blockScore_left p i k) (blockScore_right p i k)
      linarith
    · linarith
  · rw [ind_of_false h, mul_zero]
    linarith

theorem card_starts_le (m : ℕ) (hk : 0 < k) : ((starts m k).card:ℝ) ≤ m := by
  exact_mod_cast (show (starts m k).card ≤ m by rw [card_starts]; omega)

theorem tight_path (hs : ∀ k v : ℕ,
    min (k:ℝ) v + σ*k ≤ gamma/2*(k+v) ∨ M k v + 2*σ*k ≤ min (k:ℝ) v)
    (hk : 0 < k) (hε : 0 < ε)
    (he : ∀ i, blockScore p i k ≤ M k (piece p i k).length + ε*k +
      k*ind (Over k ε (win p.1 i k,piece p i k))) :
    σ * ∑ i ∈ starts p.1.length k, ind (Tight σ k i p) ≤
      gamma/2*(p.1.length+p.2.length:ℝ) - L p.1 p.2 + 2*k +
      2*ε*p.1.length + 2*∑ i ∈ starts p.1.length k, ind (Over k ε (win p.1 i k,piece p i k)) := by
  have ht := sum_le_sum (s := starts p.1.length k) fun i _ ↦ tight_charge hs p i k
    (u := ε*k+k*ind (Over k ε (win p.1 i k,piece p i k)))
    (add_nonneg (by positivity) (mul_nonneg (by positivity) (ind_nonneg _)))
    (by rw [← add_assoc]; exact he i)
  simp only [sum_add_distrib,sum_sub_distrib,← mul_sum,sum_const,nsmul_eq_mul] at ht
  have hγ : 0 ≤ gamma := G_nonneg _ _
  have hc := card_starts_le p.1.length hk
  have h₁ := mul_le_mul_of_nonneg_left (sum_piece_le p k) hγ
  have h₂ := mul_le_mul_of_nonneg_right hc (show 0 ≤ gamma * k by positivity)
  have h₃ := mul_le_mul_of_nonneg_right hc (show 0 ≤ ε * k by positivity)
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (k:ℝ))
  linarith only [ht, h₁, h₂, h₃, sum_score_ge p k]

theorem tight_E (hs : ∀ k v : ℕ,
    min (k:ℝ) v + σ*k ≤ gamma/2*(k+v) ∨ M k v + 2*σ*k ≤ min (k:ℝ) v)
    (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ m n : ℕ,
      σ * ∑ i ∈ starts m k, (pair m n).P (Tight σ k i) ≤
        gamma/2*(m+n:ℝ) - M m n + 2*k + 4*ε*(m+n) := by
  filter_upwards [over_rate hε hε, blockScore_over hε, eventually_gt_atTop 0] with k h he hk m n
  have hr : 0 < ε/k := by positivity
  have hh := grid_hits_mean hr hk h m n
  rw [← mul_assoc, mul_div_cancel₀ _ (by positivity : (k:ℝ) ≠ 0)] at hh
  have h' : σ * ∑ i ∈ starts m k, (pair m n).P (Tight σ k i) ≤
      (pair m n).E (fun p ↦ gamma/2*(m+n:ℝ) - L p.1 p.2 + 2*k + 2*ε*m +
        2*∑ i ∈ starts m k, ind (Over k ε (win p.1 i k,piece p i k))) := by
    unfold Law.P
    rw [← Law.E_sum, ← Law.mul_E]
    apply Law.E_le
    intro p hp
    obtain ⟨hx,hy⟩ := mem_pair.mp hp
    simpa only [hx,hy] using tight_path hs hk hε (he p)
  simp only [Law.E_add,Law.E_sub,Law.E_const,Law.mul_E] at h'
  unfold M
  linarith only [h',hh, mul_nonneg hε.le (Nat.cast_nonneg (α := ℝ) n)]

/-- A fixed positive fraction of *each* length is unused on typical
length-`k` segments near the square. The additive discrepancy `D` is fixed
before the long-word limit and can depend on the block size. -/
def Slack (σ : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop, ∀ D : ℕ, ∀ᶠ n : ℕ in atTop,
    ∀ m : ℕ, m ≤ n+D → n ≤ m+D →
      ∑ i ∈ starts m k, (pair m n).P (Tight σ k i) ≤ ε*n

theorem near_square (hε : 0 < ε) (D : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, m ≤ n+D → n ≤ m+D →
      gamma/2 * (m+n:ℝ) ≤ M m n + 2*D + ε*n := by
  filter_upwards [shape_approx 1 hε] with n hn m hm hm'
  have h := hn n (by simp) n (by simp)
  rw [G_diag] at h
  have ha : M n n ≤ M m n + D :=
    (M_mono hm' le_rfl).trans (M_add_left ..)
  have hb : (m:ℝ) ≤ n + (D:ℝ) := by exact_mod_cast hm
  have hc := mul_le_mul_of_nonneg_left hb (show 0 ≤ gamma from G_nonneg ..)
  linarith [mul_le_mul_of_nonneg_right gamma_upper (Nat.cast_nonneg (α := ℝ) D),
    Nat.cast_nonneg (α := ℝ) D]

theorem slack_exists : ∃ σ : ℝ, 0 < σ ∧ σ ≤ 1 ∧ Slack σ := by
  obtain ⟨σ,hσ,hσ',hs⟩ := plane_separation
  refine ⟨σ,hσ,hσ', ?_⟩
  intro ε hε
  let δ := σ*ε/16
  have hd : 0 < δ := by unfold δ; positivity
  filter_upwards [tight_E hs hd] with k hk D
  have ht := Tendsto.const_mul_atTop hd (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [near_square hd D, eventually_ge_atTop D,
    ht.eventually (eventually_ge_atTop (2*(D:ℝ)+2*k))] with n hn hnd hdk m hm hm'
  change 2*(D:ℝ)+2*k ≤ δ*n at hdk
  have hm₂ : (m:ℝ) ≤ 2*n := by exact_mod_cast (show m ≤ 2*n by omega)
  apply le_of_mul_le_mul_left _ hσ
  have hg := hk m n
  have hl := hn m hm hm'
  have hu := mul_le_mul_of_nonneg_left hm₂ hd.le
  have hz : 0 ≤ δ*n := by positivity
  unfold δ at *
  linarith only [hdk,hg,hl,hu,hz]

end Waterman
