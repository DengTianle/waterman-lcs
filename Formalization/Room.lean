module

public import Formalization.Pool
public import Formalization.Slack

/-!
# Room for improvement in the pooled law

We use the gap from the chord to force an average gain. To control the X
length tail we clip the length used by the shape at twice the Y width.
A strictly positive slope bound on the compact band then charges every
discarded letter. This also takes care of the terminal horizontal run.
-/

@[expose] public section
noncomputable section
open Real Filter
namespace Waterman

structure Band (ρ : ℝ) (m n : ℕ) : Prop where
  low : (1/2+ρ)*n ≤ (m:ℝ)
  high : (m:ℝ) ≤ (2-ρ)*n

variable {ρ ε δ : ℝ} {m n a b q : ℕ}

theorem Band.upper (h : Band ρ m n) (hr : 0 < ρ) : m ≤ 2*n := by
  exact_mod_cast (show (m:ℝ) ≤ 2*n by nlinarith [h.high])

theorem Band.lower (h : Band ρ m n) (hr : 0 < ρ) : n ≤ 2*m := by
  exact_mod_cast (show (n:ℝ) ≤ 2*m by nlinarith [h.low])

theorem Band.inverse (h : Band ρ m n) (hr : 0 < ρ) : Band (ρ/4) n m := by
  have he : (m:ℝ) ≤ 2*n := by exact_mod_cast h.upper hr
  constructor <;> linarith [h.low,h.high,mul_le_mul_of_nonneg_left he hr.le,
    mul_nonneg hr.le (Nat.cast_nonneg (α := ℝ) n)]

theorem G_two (n : ℕ) : G (2*n) n = n := by
  simpa [G_two_one,Nat.mul_comm n 2] using G_mul n 2 1

theorem G_gap (hr : 0 < ρ) : ∃ δ : ℝ, 0 < δ ∧
    ∀ m n : ℕ, Band ρ m n → G m n + δ*n ≤ n := by
  obtain ⟨δ,hδ,h⟩ := interior_embedding hr
  refine ⟨δ,hδ,?_⟩
  intro m n hm
  rw [G_comm, ← le_sub_iff_add_le]
  apply le_of_tendsto (tendsto_shape n m)
  filter_upwards [eventually_gt_atTop 0] with r hr'
  have hv := h (r*n) (r*m) (by
    push_cast
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left hm.low (by positivity)) (by
    push_cast
    rw [mul_left_comm (2-ρ)]
    exact mul_le_mul_of_nonneg_left hm.high (by positivity))
  have hd := hv.trans (min_le_left ..)
  push_cast at hd
  rw [div_le_iff₀ (by positivity : (0:ℝ) < r)]
  linarith

theorem G_slope (hδ : 0 < δ) (hg : G m n + δ*n ≤ n) (hm : m < 2*n) (ha : a ≤ m) :
    G a n + δ/2*((m:ℝ)-a) ≤ G m n := by
  have h₁ : (2*n-m)*a + (m-a)*(2*n) = (2*n-m+(m-a))*m := by
    apply Nat.cast_injective (R := ℝ)
    push_cast [Nat.cast_sub ha,Nat.cast_sub hm.le]
    ring
  have h₂ : (2*n-m)*n + (m-a)*n = (2*n-m+(m-a))*n := by ring
  have hs := G_super ((2*n-m)*a) ((2*n-m)*n) ((m-a)*(2*n)) ((m-a)*n)
  rw [h₁,h₂,G_mul,G_mul,G_mul,G_two,Nat.cast_add,Nat.cast_sub ha,Nat.cast_sub hm.le] at hs
  push_cast at hs
  have he : (m:ℝ) < 2*n := by exact_mod_cast hm
  have hae : (a:ℝ) ≤ m := by exact_mod_cast ha
  apply le_of_mul_le_mul_left _ (sub_pos.mpr he)
  linarith only [hs,mul_le_mul_of_nonneg_left hg (sub_nonneg.mpr hae),
    mul_nonneg (show 0 ≤ δ/2*((m:ℝ)-a) from mul_nonneg (by positivity) (sub_nonneg.mpr hae)) (Nat.cast_nonneg (α := ℝ) m)]

def dev (b : ℕ) (p : Input) := max (score p - M b p.1.length) 0
def room (p : Input) := min (p.2.length:ℝ) p.1.length - score p
def excess (b : ℕ) (p : Input) := width p - (↑(min p.1.length (2*b)):ℝ)

theorem room_nonneg (p : Input) : 0 ≤ room p :=
  sub_nonneg.mpr (le_min (L_le_right ..) (L_le_left ..))

theorem excess_nonneg (b : ℕ) (p : Input) : 0 ≤ excess b p :=
  sub_nonneg.mpr (Nat.cast_le.mpr (min_le_left ..))

theorem dev_over (hε : 0 < ε) :
    ∀ᶠ b : ℕ in atTop, ∀ p : Input, p.2.length = b →
      dev b p ≤ ε*b + b*ind (Over b ε p.swap) := by
  filter_upwards [shape_approx 2 hε] with b hg p hp
  have hl := L_le_right p.1 p.2
  rw [hp] at hl
  refine max_le ?_ (add_nonneg (by positivity) (mul_nonneg (by positivity) (ind_nonneg _)))
  by_cases ho : Over b ε p.swap
  · rw [ind_of_true ho,mul_one]
    unfold score
    linarith [M_nonneg b p.1.length,mul_nonneg hε.le (Nat.cast_nonneg (α := ℝ) b)]
  rw [ind_of_false ho,mul_zero,add_zero,score,L_comm]
  by_cases hv : p.1.length ≤ 2*b
  · exact sub_le_iff_le_add'.mpr (le_of_not_ge (fun he ↦ ho ⟨hv,he⟩))
  have he := hg b (by omega) (2*b) le_rfl
  rw [G_comm,G_two] at he
  rw [L_comm]
  linarith [M_mono (le_refl b) (le_of_not_ge hv)]

theorem pooled_dev (hε : 0 < ε) :
    ∀ᶠ b : ℕ in atTop, ∀ q m : ℕ, 0 < q → m ≤ 2*(b*q) →
      (pooled m b q).E (dev b) ≤ ε*b := by
  filter_upwards [dev_over (show 0 < ε/2 by positivity),
    over_rate (show 0 < ε/2 by positivity) (show 0 < ε/6 by positivity),
    eventually_gt_atTop 0] with b hd ht hb q m hq hm
  have he := pooled_hits hq hb hm (by positivity) ht
  refine le_trans ((pooled m b q).E_le (fun p hp ↦ hd p (pooled_width hq hp))) ?_
  rw [Law.E_add, Law.E_const, Law.mul_E]
  rw [Law.P] at he
  have hbr : (0:ℝ) < b := by positivity
  have h₁ := mul_le_mul_of_nonneg_left he hbr.le
  field_simp at h₁
  linarith [mul_le_mul_of_nonneg_left h₁ hbr.le]

theorem room_charge (hδ : 0 < δ) (hg : ∀ a : ℕ, Band ε a b →
    M b a + δ*b ≤ min (b:ℝ) a) (hε : 0 < ε) (p : Input) (hp : p.2.length = b) :
    δ*(score p - (width p + b)/3 - ε*b) ≤ room p + dev b p := by
  have hl : score p ≤ min (b:ℝ) p.1.length := by
    rw [← hp]
    exact le_min (L_le_right ..) (L_le_left ..)
  have ht := mul_le_mul_of_nonneg_left (hl.trans (min_le_left ..)) hδ.le
  have h₀ : 0 ≤ ε*b := by positivity
  have hw : 0 ≤ width p + b := by unfold width; positivity
  by_cases h : Band ε p.1.length b
  · have he := hg _ h
    have hd : score p - M b p.1.length ≤ dev b p := le_max_left .. 
    rw [room,hp]
    linarith [mul_nonneg hδ.le h₀,mul_nonneg hδ.le hw]
  have hx : score p ≤ (width p + b)/3 + ε*b := by
    unfold width
    by_contra! e
    apply h
    constructor <;> linarith [hl.trans (min_le_left ..),hl.trans (min_le_right ..)]
  exact le_trans (mul_nonpos_of_nonneg_of_nonpos hδ.le (by linarith))
    (add_nonneg (room_nonneg _) (le_max_right ..))

theorem pooled_room (hr : 0 < ρ) :
    ∃ β : ℝ, 0 < β ∧ ∀ᶠ b : ℕ in atTop, ∀ q m : ℕ, 0 < q → Band ρ m (b*q) →
      5*β*b ≤ (pooled m b q).E room := by
  obtain ⟨δ,hδ,hg⟩ := interior_embedding (by positivity : 0 < ρ/10000)
  let β := δ*ρ/60000
  refine ⟨β,by unfold β; positivity,?_⟩
  obtain ⟨N,hN⟩ := eventually_atTop.1 (mean_interior hr)
  filter_upwards [eventually_ge_atTop N,pooled_dev (by unfold β; positivity : 0 < β)]
    with b hb hd q m hq hm
  have he := hN (b*q) (hb.trans (Nat.le_mul_of_pos_right b hq)) m hm.low hm.high
  have hu := hd q m hq (hm.upper hr)
  have hc := (pooled m b q).E_le (fun p hp ↦ room_charge hδ
    (ε := ρ/10000) (fun a h ↦ hg b a h.low h.high) (by positivity) p (pooled_width hq hp))
  simp only [Law.mul_E,Law.E_add,Law.E_sub,Law.E_const,Law.E_div] at hc
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < q by positivity)
  have ht := mul_le_mul_of_nonneg_left (hc.trans (add_le_add_right hu _))
    (Nat.cast_nonneg (α := ℝ) q)
  push_cast at he
  unfold β at *
  linarith only [ht,mul_le_mul_of_nonneg_left he hδ.le,
    congrArg (δ * ·) (pooled_width_mean hq m b), congrArg (δ * ·) (pooled_score hq m b)]

def clipped (b : ℕ) (A : Pieces) : ℕ := (A.map (fun p ↦ min p.1.length (2*b))).sum

theorem clipped_le (b : ℕ) (A : Pieces) : clipped b A ≤ (join A).1.length := by
  induction A with
  | nil => simp [clipped]
  | cons p A ih =>
    simp only [clipped,List.map_cons,List.sum_cons,join_cons,concat,List.length_append]
    exact Nat.add_le_add (min_le_left ..) ih

theorem sum_excess (b : ℕ) (A : Pieces) :
    (A.map (excess b)).sum = width (join A) - clipped b A := by
  induction A with
  | nil => simp [clipped,width]
  | cons p A ih =>
    rw [List.map_cons,List.sum_cons,ih]
    simp [excess,width,clipped,concat]
    ring

theorem score_clipped (b : ℕ) (A : Pieces) (hw : ∀ p ∈ A, p.2.length = b) :
    (A.map score).sum ≤ G (clipped b A) (join A).2.length + (A.map (dev b)).sum := by
  induction A with
  | nil => simp
  | cons p A ih =>
    have hp := hw p List.mem_cons_self
    have hg : score p ≤ G (min p.1.length (2*b)) b + dev b p := by
      rcases le_total p.1.length (2*b) with h|h
      · rw [min_eq_left h,G_comm]
        linarith [M_le_G b p.1.length,show score p - M b p.1.length ≤ dev b p from le_max_left ..]
      · rw [min_eq_right h,G_two]
        have he := L_le_right p.1 p.2
        rw [hp] at he
        exact he.trans (le_add_of_nonneg_right (le_max_right ..))
    have ht := ih (fun x hx ↦ hw x (List.mem_cons_of_mem _ hx))
    have he : clipped b (p::A) = min p.1.length (2*b) + clipped b A := by simp [clipped]
    rw [he,join_cons,concat]
    simp only [List.length_append,hp,List.map_cons,List.sum_cons]
    linarith only [hg,ht,G_super (min p.1.length (2*b)) b (clipped b A) (join A).2.length]

theorem score_charge (hδ : 0 < δ) (hg : G m n + δ*n ≤ n) (hm : m < 2*n)
    (A : Pieces) (hw : ∀ p ∈ A, p.2.length = b) (hx : (join A).1.length = m)
    (hy : (join A).2.length = n) :
    (A.map score).sum + δ/2*(A.map (excess b)).sum ≤ G m n + (A.map (dev b)).sum := by
  have ht := score_clipped b A hw
  rw [hy] at ht
  rw [sum_excess,width,hx]
  have ha := clipped_le b A
  rw [hx] at ha
  linarith [G_slope hδ hg hm ha]

/-- The expected total overshoot of long X pieces, per block, is o(b).
This suffices even if q grows arbitrarily fast compared with b. -/
theorem pooled_excess (hr : 0 < ρ) (hε : 0 < ε) :
    ∀ᶠ b : ℕ in atTop, ∀ q m : ℕ, 0 < q → Band ρ m (b*q) →
      (pooled m b q).E (excess b) ≤ ε*b := by
  obtain ⟨δ,hδ,hg⟩ := G_gap hr
  obtain ⟨N,hN⟩ := eventually_atTop.1 (shape_approx 2 (by positivity : 0 < δ*ε/4))
  filter_upwards [eventually_ge_atTop N,eventually_gt_atTop 0,pooled_dev
    (by positivity : 0 < δ*ε/4)] with b hb hb' hd q m hq hm
  have hl := hm.upper hr
  have ht := hN (b*q) (hb.trans (Nat.le_mul_of_pos_right _ hq)) m hl (b*q) (by omega)
  have hu := hd q m hq hl
  have hs : m < 2*(b*q) := by
    exact_mod_cast (show (m:ℝ) < 2*(b*q:ℕ) by
      linarith [hm.high,show 0 < ρ*(b*q:ℕ) by positivity])
  have hc := (pair m (b*q)).E_le (fun w hw ↦
    score_charge hδ (hg _ _ hm) hs (blocks b q w)
      (fun _ hx ↦ (division_blocks hq (mem_pair.mp hw).2).width hx)
      (by rw [join_blocks hq (mem_pair.mp hw).2]; exact (mem_pair.mp hw).1)
      (by rw [join_blocks hq (mem_pair.mp hw).2]; exact (mem_pair.mp hw).2))
  simp only [Law.E_add,Law.mul_E,Law.E_const,← E_pooled hq,pooled_score hq] at hc
  apply le_of_mul_le_mul_left _ (show 0 < δ*(q:ℝ) by positivity)
  push_cast at ht
  linarith only [ht,hc,mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α := ℝ) q)]

end Waterman
