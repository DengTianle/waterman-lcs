module

public import Formalization.ListLaw
public import Formalization.Windows

/-!
# Mutual information, variable word lengths and binary mixtures
-/

@[expose] public section
noncomputable section
open Real Finset Filter
namespace Waterman

variable {α β γ : Type} {m n : ℕ} {x : Word} {p : Input} {r : ℝ}

namespace Law

variable {μ ν : Law α} {Q : Law (α × β)}

def info (Q : Law (α × β)) := (Q.map Prod.fst).H + (Q.map Prod.snd).H - Q.H

theorem ac_product (Q : Law (α × β)) :
    AC Q ((Q.map Prod.fst).prod (Q.map Prod.snd)) :=
  fun _ hp ↦ (mem_prod _ _).mpr ⟨map_mem hp _,map_mem hp _⟩

theorem KL_product (Q : Law (α × β)) :
    Q.KL ((Q.map Prod.fst).prod (Q.map Prod.snd)) = Q.info := by
  rw [KL_eq]
  have e (p : α × β) (hp : p ∈ Q.supp) :
      log (((Q.map Prod.fst).prod (Q.map Prod.snd)).mass p) =
      log ((Q.map Prod.fst).mass p.1) + log ((Q.map Prod.snd).mass p.2) :=
    log_joint (map_mem hp Prod.fst) (k := fun _ ↦ Q.map Prod.snd) (map_mem hp Prod.snd)
  rw [E_congr _ e,E_add,info,H,H,H,E_map,E_map]
  ring

theorem info_nonneg (Q : Law (α × β)) : 0 ≤ Q.info := by
  rw [← KL_product]
  exact Q.ac_product.KL_nonneg

theorem H_subadd (Q : Law (α × β)) : Q.H ≤ (Q.map Prod.fst).H + (Q.map Prod.snd).H :=
  sub_nonneg.mp Q.info_nonneg

theorem info_swap (Q : Law (α × β)) : (Q.map Prod.swap).info = Q.info := by
  rw [info,H_map_eq _ _ Prod.swap (fun _ _ ↦ rfl),map_map,map_map,info,add_comm]
  rfl

theorem info_joint (μ : Law α) (k : α → Law β) :
    (μ.joint k).info = (μ.bind k).H - μ.E (fun x ↦ (k x).H) := by
  rw [info,fst_joint,snd_joint,H_joint]
  ring

theorem info_le_KL (μ : Law α) (k : α → Law β) (ν : Law β)
    (h : ∀ x ∈ μ.supp, AC (k x) ν) :
    (μ.joint k).info ≤ μ.E (fun x ↦ (k x).KL ν) := by
  have ha : AC (μ.bind k) ν := by
    intro y hy
    obtain ⟨x,hx,hy⟩ := (mem_bind _).mp hy
    exact h x hx hy
  have he := ha.KL_nonneg
  rw [KL_eq,E_bind] at he
  simp only [info_joint,KL_eq,E_sub,E_neg]
  linarith

theorem info_channel (Q : Law (α × β)) (k : α → Law γ) :
    (Q.bind (fun p ↦ (k p.1).map (fun z ↦ (z,p.2)))).info ≤ Q.info := by
  let f := fun p : α × β ↦ (k p.1).map (fun z ↦ (z,p.2))
  have e := Q.ac_product.KL_kernel_le f
  have hf : (Q.bind f).map Prod.fst = (Q.map Prod.fst).bind k := by ext; rfl
  have hg : (Q.bind f).map Prod.snd = Q.map Prod.snd := by ext; simp [f]
  have hh : ((Q.map Prod.fst).prod (Q.map Prod.snd)).bind f =
      ((Q.bind f).map Prod.fst).prod ((Q.bind f).map Prod.snd) := by
    rw [hf,hg]
    ext g
    simp only [E_bind,E_prod,f,E_map]
    exact Q.E_congr fun p _ ↦ Q.comm (k p.1) (fun t z ↦ g (z,t.2))
  rw [hh,KL_product,KL_product] at e
  exact e

theorem info_map_fst (Q : Law (α × β)) (f : α → γ) :
    (Q.map fun p ↦ (f p.1,p.2)).info ≤ Q.info :=
  Q.info_channel (fun x ↦ point (f x))

end Law

theorem log2_le : log 2 ≤ 1 := by
  linarith [log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]

theorem log2_pos : 0 < log 2 := log_pos (by norm_num)

def bits (p : Input) := (p.1.length + p.2.length:ℝ)*log 2
def charge (Q : Law Input) := Q.E bits - Q.H

theorem mass_U_len (hx : x.length = m) : (U m).mass x = exp (-(m*log 2)) := by
  rw [mass_U,ite_eq_left hx,exp_neg,exp_natCast_mul,exp_log (by norm_num : (0:ℝ) < 2),inv_pow]

theorem mass_pair (hp : p ∈ (pair m n).supp) : (pair m n).mass p = exp (-bits p) := by
  obtain ⟨h₁,h₂⟩ := mem_pair.mp hp
  rw [pair,← Prod.mk.eta (p := p),Law.mass_prod,mass_U_len h₁,mass_U_len h₂,← exp_add]
  simp [bits,h₁,h₂,add_mul,add_comm]

theorem H_U (m : ℕ) : (U m).H = m*log 2 := by
  rw [Law.H]
  have h : (U m).E (fun x ↦ log ((U m).mass x)) = (U m).E (fun _ ↦ -(m*log 2)) :=
    Law.E_congr _ fun _ hx ↦ by rw [mass_U_len (mem_U.mp hx),log_exp]
  rw [h,Law.E_const,neg_neg]

theorem KL_U {μ : Law Word} (h : ∀ x ∈ μ.supp, x.length = m) :
    μ.KL (U m) = m*log 2 - μ.H := by
  rw [Law.KL_eq,μ.E_congr (fun x hx ↦ congrArg log (mass_U_len (h x hx))),Law.E_const,log_exp]
  ring

theorem KL_pair {Q : Law Input} (h : Q.AC (pair m n)) :
    Q.KL (pair m n) = charge Q := by
  rw [Law.KL_eq,charge,Q.E_congr (fun x hx ↦ congrArg log (mass_pair (h hx)))]
  simp only [log_exp,Law.E_neg]
  ring

@[simp] theorem charge_pair (m n : ℕ) : charge (pair m n) = 0 := by
  rw [← KL_pair (Law.AC.refl (pair m n)),Law.KL_self]

theorem H_fixed {μ : Law Word} (h : ∀ x ∈ μ.supp, x.length = m) : μ.H ≤ m*log 2 := by
  have e : μ.AC (U m) := fun x hx ↦ mem_U.mpr (h x hx)
  exact sub_nonneg.mp ((KL_U h) ▸ e.KL_nonneg)

theorem H_length (μ : Law Word) :
    μ.H ≤ (μ.map List.length).H + μ.E (fun x ↦ (x.length:ℝ))*log 2 := by
  rw [μ.H_chain List.length,← Law.E_mul]
  apply add_le_add_right
  change (μ.map List.length).E _ ≤ (μ.map List.length).E (fun n ↦ n*log 2)
  apply Law.E_le
  exact fun _ hn ↦ H_fixed (fun _ hx ↦ ((Law.mem_fiber hn).mp hx).2)

def geomCost (r : ℝ) := log (1-exp (-r))⁻¹

theorem geomCost_nonneg (hr : 0 < r) : 0 ≤ geomCost r := by
  apply log_nonneg
  rw [← one_div,le_div_iff₀ (sub_pos.mpr (exp_lt_one_iff.mpr (by linarith)))]
  linarith [exp_pos (-r)]

theorem H_nat (μ : Law ℕ) (hr : 0 < r) :
    μ.H ≤ r*μ.E (fun n ↦ (n:ℝ)) + geomCost r := by
  obtain ⟨k,hk⟩ := exists_nat_subset_range μ.supp
  have e := μ.H_bound (fun n ↦ -(r*n)) (c := geomCost r) (by
    rw [geomCost,exp_log (inv_pos.mpr (sub_pos.mpr (exp_lt_one_iff.mpr (by linarith))))]
    exact (sum_le_sum_of_subset_of_nonneg hk fun _ _ _ ↦ (exp_pos _).le).trans (geom_exp_le hr k))
  rw [Law.E_neg,Law.mul_E] at e
  linarith

theorem H_word (μ : Law Word) (hr : 0 < r) :
    μ.H ≤ r*μ.E (fun x ↦ (x.length:ℝ)) + geomCost r +
      μ.E (fun x ↦ (x.length:ℝ))*log 2 :=
  (H_length μ).trans (add_le_add_left (H_nat (μ.map List.length) hr) _)

theorem charge_info (Q : Law Input) (hr : 0 < r) (hn : ∀ p ∈ Q.supp, p.2.length = n) :
    Q.info ≤ charge Q + r*Q.E (fun p ↦ (p.1.length:ℝ)) + geomCost r := by
  have hf := H_word (Q.map Prod.fst) hr
  have hs : (Q.map Prod.snd).H ≤ n*log 2 := by
    apply H_fixed
    intro x hx
    obtain ⟨p,hp,rfl⟩ := (Law.mem_map _).mp hx
    exact hn p hp
  have e : Q.E (fun p ↦ (p.2.length:ℝ)) = n :=
    (Q.E_congr (fun p hp ↦ congrArg Nat.cast (hn p hp))).trans (Q.E_const _)
  rw [Law.E_map] at hf
  unfold Law.info charge bits
  simp only [Law.E_mul,Law.E_add,e]
  linarith

/-- A nondegenerate binary choice. -/
structure Rate where
  s : ℝ
  pos : 0 < s
  lt : s < 1

namespace Rate

variable (t : Rate)

theorem gap : 0 < 1-t.s := sub_pos.mpr t.lt

def coin : Law Bool where
  E f := (1-t.s)*f false + t.s*f true
  norm := by ring
  finite := by
    refine ⟨{false,true},fun b ↦ if b then t.s else 1-t.s,?_,fun f ↦ ?_⟩
    · intro b _
      cases b
      · exact t.gap.le
      · exact t.pos.le
    · simp

def mix (μ ν : Law α) : Law α := t.coin.bind fun c ↦ if c then ν else μ

@[simp] theorem E_mix (μ ν : Law α) (f : α → ℝ) :
    (t.mix μ ν).E f = (1-t.s)*μ.E f + t.s*ν.E f := rfl

theorem mass_mix (μ ν : Law α) (x : α) :
    (t.mix μ ν).mass x = (1-t.s)*μ.mass x + t.s*ν.mass x := rfl

@[simp] theorem mem_mix {μ ν : Law α} {x : α} :
    x ∈ (t.mix μ ν).supp ↔ x ∈ μ.supp ∨ x ∈ ν.supp := by
  rw [Law.mem_supp,mass_mix,Law.mem_supp,Law.mem_supp]
  constructor
  · contrapose!
    intro h
    exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos t.gap.le h.1)
      (mul_nonpos_of_nonneg_of_nonpos t.pos.le h.2)
  · rintro (h|h)
    · exact add_pos_of_pos_of_nonneg (mul_pos t.gap h) (mul_nonneg t.pos.le (ν.mass_nonneg x))
    · exact add_pos_of_nonneg_of_pos (mul_nonneg t.gap.le (μ.mass_nonneg x)) (mul_pos t.pos h)

theorem left (μ ν : Law α) : μ.AC (t.mix μ ν) := fun _ hx ↦ (t.mem_mix).mpr (Or.inl hx)
theorem right (μ ν : Law α) : ν.AC (t.mix μ ν) := fun _ hx ↦ (t.mem_mix).mpr (Or.inr hx)

theorem charge_mix (μ ν : Law Input) :
    charge (t.mix μ ν) - charge μ ≤ t.s*(charge ν - charge μ - ν.KL (t.mix μ ν)) := by
  have h := mul_nonneg t.gap.le (t.left μ ν).KL_nonneg
  simp only [charge,Law.KL_eq,Law.H,E_mix] at h ⊢
  linarith

end Rate

end Waterman
