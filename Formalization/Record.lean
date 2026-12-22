module

public import Formalization.Whole

/-!
# An input-independent reference for the selection record (Section 8)

A slot at each original X position can mark the start of a nonempty
interval and supply a length and an internal mask. We never record empty
intervals. A selected start costs the log of a geometric length weight
and the log of an extra marking probability. The thinning probability
itself cancels from the likelihood ratio.
-/

@[expose] public section
noncomputable section
open Real List
namespace Waterman

variable {α β : Type} {μ ν : Law α} {P Q : Law β} {u v : ℝ} {m n : ℕ}

structure Budget (μ ν : Law α) (u : ℝ) : Prop where
  ac : μ.AC ν
  le : μ.KL ν ≤ u

namespace Budget

theorem nonneg (h : Budget μ ν u) : 0 ≤ u := h.ac.KL_nonneg.trans h.le

theorem mono (h : Budget μ ν u) (he : u ≤ v) : Budget μ ν v := ⟨h.ac,h.le.trans he⟩

theorem refl (μ : Law α) : Budget μ μ 0 := ⟨.refl _,by simp⟩

theorem map (h : Budget μ ν u) (f : α → β) : Budget (μ.map f) (ν.map f) u :=
  ⟨h.ac.map f,(h.ac.KL_map_le f).trans h.le⟩

theorem prod (h : Budget μ ν u) (g : Budget P Q v) :
    Budget (μ.prod P) (ν.prod Q) (u+v) :=
  ⟨fun _ hx ↦ (Law.mem_prod _ _).mpr ⟨h.ac ((Law.mem_prod _ _).mp hx).1,
    g.ac ((Law.mem_prod _ _).mp hx).2⟩,
    (h.ac.KL_prod g.ac).trans_le (add_le_add h.le g.le)⟩

theorem point {x : α} (hx : 0 < ν.mass x) (h : -log (ν.mass x) ≤ u) :
    Budget (Law.point x) ν u := by
  refine ⟨fun y hy ↦ by rw [Law.mem_point.mp hy]; exact (Law.mem_supp _).mpr hx,?_⟩
  simpa [Law.KL,Law.mass,Law.P] using h

theorem cons {P : Law (List α)} (h : Budget μ ν u) (g : Budget P (ν.iid n) v) :
    Budget (μ.bind fun x ↦ P.map (x::·)) (ν.iid (n+1)) (u+v) :=
  (h.prod g).map (fun p ↦ p.1::p.2)

theorem blanks {x : α} (h : Budget (Law.point x) ν u) (n : ℕ) :
    Budget (Law.point (replicate n x)) (ν.iid n) (n*u) := by
  induction n with
  | zero => simpa [Law.iid] using refl (Law.point ([] : List α))
  | succ n ih =>
    rw [replicate_succ,Nat.cast_succ,add_mul,one_mul,add_comm _ u]
    exact h.cons ih

theorem append {P Q : Law (List α)} (h : Budget P (ν.iid m) u) (g : Budget Q (ν.iid n) v) :
    Budget (P.bind fun x ↦ Q.map (fun y ↦ x ++ y)) (ν.iid (m+n)) (u+v) := by
  have e : ((ν.iid m).prod (ν.iid n)).map (fun p ↦ p.1 ++ p.2) = ν.iid (m+n) := by
    ext f
    clear h
    induction m generalizing f with
    | zero => simp [Law.iid]
    | succ m ih =>
      rw [Nat.succ_add,Law.E_iid_succ]
      simp only [Law.E_map,Law.E_prod,Law.E_iid_succ,cons_append] at *
      exact ν.E_congr fun x _ ↦ ih (fun z ↦ f (x::z))
  rw [← e]
  exact (h.prod g).map (fun p ↦ p.1 ++ p.2)

end Budget

namespace Record

abbrev Slot := Option (ℕ × Word)
abbrev Ref := ℕ → Law Word

variable {r : ℝ} {a : ℕ} {P : Law Word} {R : Ref}

def geoRate (hr : 0 < r) : Rate :=
  ⟨1-exp (-r),sub_pos.mpr (exp_lt_one_iff.mpr (by linarith)),
    sub_lt_self _ (exp_pos _)⟩

theorem geo_le (hr : 0 < r) : (geoRate hr).s ≤ r := by
  simp only [geoRate]
  linarith [add_one_le_exp (-r)]

def geom (hr : 0 < r) : ℕ → Law ℕ
  | 0 => Law.point 0
  | m+1 => (geoRate hr).mix ((geom hr m).map Nat.succ) (Law.point 0)

theorem geom_mass (hr : 0 < r) (ha : a ≤ m) :
    (geoRate hr).s * exp (-(r*a)) ≤ (geom hr m).mass a := by
  induction m generalizing a with
  | zero =>
    have h := (geoRate hr).lt.le
    simpa [Nat.eq_zero_of_le_zero ha,geom,Law.mass,Law.P] using h
  | succ m ih =>
    rw [geom,Rate.mass_mix]
    cases a with
    | zero =>
      have he := mul_nonneg (geoRate hr).gap.le (((geom hr m).map Nat.succ).mass_nonneg 0)
      have h : (Law.point (0:ℕ)).mass 0 = 1 := by simp [Law.mass,Law.P]
      rw [h,Nat.cast_zero,mul_zero,neg_zero,exp_zero]
      exact le_add_of_nonneg_left he
    | succ a =>
      have e : ((geom hr m).map Nat.succ).mass (a+1) = (geom hr m).mass a := by
        simp [Law.mass,Law.P]
      have h : 1 - (geoRate hr).s = exp (-r) := by simp [geoRate]
      rw [e,h,Nat.cast_succ,show -(r*((a:ℝ)+1)) = -r + -(r*a) by ring,exp_add,mul_left_comm]
      exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left (ih (Nat.le_of_succ_le_succ ha))
        (exp_pos _).le) (mul_nonneg (geoRate hr).pos.le (Law.mass_nonneg ..))

def markRate (hr : 0 < r) (t : Rate) : Rate :=
  ⟨t.s*(geoRate hr).s,mul_pos t.pos (geoRate hr).pos,
    (mul_le_of_le_one_right t.pos.le (geoRate hr).lt.le).trans_lt t.lt⟩

def refSlot (hr : 0 < r) (t : Rate) (R : Ref) (m : ℕ) : Law Slot :=
  (markRate hr t).mix (Law.point none) (((geom hr m).joint R).map some)

def start (t : Rate) (a : ℕ) (P : Law Word) : Law Slot :=
  t.mix (Law.point none) (P.map (fun x ↦ some (a,x)))

theorem ref_none (hr : 0 < r) (t : Rate) (R : Ref) (m : ℕ) :
    (refSlot hr t R m).mass none = 1 - t.s*(geoRate hr).s := by
  simp [refSlot,markRate,Law.mass,Law.P]

theorem ref_some (hr : 0 < r) (t : Rate) (R : Ref) (m a : ℕ) (x : Word) :
    (refSlot hr t R m).mass (some (a,x)) =
      t.s*(geoRate hr).s*((geom hr m).mass a * (R a).mass x) := by
  rw [refSlot,Rate.mass_mix,← Law.mass_joint]
  have he : (((geom hr m).joint R).map some).mass (some (a,x)) =
      ((geom hr m).joint R).mass (a,x) := by simp [Law.mass,Law.P]
  have h : (Law.point (none : Slot)).mass (some (a,x)) = 0 := by simp [Law.mass,Law.P]
  rw [he,h,mul_zero,zero_add]
  rfl

theorem start_none (t : Rate) (a : ℕ) (P : Law Word) : (start t a P).mass none = 1-t.s := by
  simp [start,Law.mass,Law.P]

theorem start_some (t : Rate) (a : ℕ) (P : Law Word) (x : Word) :
    (start t a P).mass (some (a,x)) = t.s*P.mass x := by
  simp [start,Law.mass,Law.P]

theorem ref_pos (hr : 0 < r) (t : Rate) (R : Ref) (m : ℕ) :
    0 < (refSlot hr t R m).mass none := by
  rw [ref_none]
  exact (markRate hr t).gap

theorem ref_lower (hr : 0 < r) (t : Rate) (R : Ref) (ha : a ≤ m) (x : Word) :
    t.s*((geoRate hr).s^2*exp (-(r*a)))*(R a).mass x ≤
      (refSlot hr t R m).mass (some (a,x)) := by
  rw [ref_some]
  have h := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (geom_mass hr ha) ((R a).mass_nonneg x))
    (mul_pos t.pos (geoRate hr).pos).le
  linarith only [h]

theorem blank_cost (hr : 0 < r) (hr' : r ≤ 1/2) (t : Rate) (R : Ref) (m : ℕ) :
    Budget (Law.point none) (refSlot hr t R m) (2*t.s*r) := by
  have hp := ref_pos hr t R m
  apply Budget.point hp
  rw [← log_inv]
  refine le_trans (log_le_sub_one_of_pos (inv_pos.mpr hp)) ?_
  have he : t.s*(geoRate hr).s ≤ t.s*r :=
    mul_le_mul_of_nonneg_left (geo_le hr) t.pos.le
  have hl : 1/2 ≤ (refSlot hr t R m).mass none := by
    rw [ref_none]
    linarith [mul_le_of_le_one_left hr.le t.lt.le]
  rw [sub_le_iff_le_add,← one_div,div_le_iff₀ hp]
  have h₁ := mul_le_mul_of_nonneg_left hl (show 0 ≤ 2*t.s*r from
    mul_nonneg (mul_nonneg (by norm_num) t.pos.le) hr.le)
  rw [ref_none] at h₁ ⊢
  linarith

theorem start_cost (hr : 0 < r) (t : Rate) (ha : a ≤ m) (h : Budget P (R a) u) :
    Budget (start t a P) (refSlot hr t R m) (t.s*(u + 2*geomCost r + r*a)) := by
  have hx (x : Word) (h₀ : x ∈ P.supp) :
      0 < t.s*((geoRate hr).s^2*exp (-(r*a)))*(R a).mass x :=
    mul_pos (mul_pos t.pos (mul_pos (pow_pos (geoRate hr).pos _) (exp_pos _)))
      ((Law.mem_supp _).mp (h.ac h₀))
  constructor
  · intro c hc
    rw [start,Rate.mem_mix,Law.mem_point,Law.mem_map] at hc
    rcases hc with rfl|⟨x,he,rfl⟩
    · exact (Law.mem_supp _).mpr (ref_pos ..)
    · exact (Law.mem_supp _).mpr ((hx _ he).trans_le (ref_lower hr t R ha x))
  rw [Law.KL]
  conv_lhs => arg 1; unfold start
  rw [Rate.E_mix,Law.E_point,Law.E_map]
  have hn : log ((start t a P).mass none) - log ((refSlot hr t R m).mass none) ≤ 0 := by
    rw [start_none,ref_none]
    exact sub_nonpos.mpr (log_le_log t.gap (sub_le_sub_left
      (mul_le_of_le_one_right t.pos.le (geoRate hr).lt.le) _))
  refine le_trans (add_le_of_nonpos_left (mul_nonpos_of_nonneg_of_nonpos t.gap.le hn)) ?_
  apply mul_le_mul_of_nonneg_left _ t.pos.le
  refine le_trans ?_ (add_le_add_left (add_le_add_left h.le _) _)
  rw [Law.KL,← P.E_const (2*geomCost r),← P.E_const (r*a),← Law.E_add,← Law.E_add]
  apply Law.E_le
  intro x he
  have hs := (Law.mem_supp _).mp he
  have hv := (Law.mem_supp _).mp (h.ac he)
  refine le_trans (sub_le_sub_left (log_le_log (hx x he) (ref_lower hr t R ha x)) _) ?_
  rw [start_some,log_mul t.pos.ne' hs.ne',log_mul (ne_of_gt
    (mul_pos t.pos (mul_pos (pow_pos (geoRate hr).pos _) (exp_pos _)))) hv.ne',
    log_mul t.pos.ne' (mul_pos (pow_pos (geoRate hr).pos _) (exp_pos _)).ne',
    log_mul (pow_pos (geoRate hr).pos _).ne' (exp_pos _).ne',log_pow,log_exp]
  simp only [geoRate,geomCost,log_inv,Nat.cast_ofNat]
  linarith

end Record
end Waterman
