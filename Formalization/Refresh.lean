module

public import Formalization.Decouple

/-!
# Restoring uniformity on selected coordinates (26)

For each fixed mask split a word into retained and selected subsequences.
The transport cost is charged only on the selected subsequence. Averaging
over the masks then charges the information shared by the word and mask.
-/

@[expose] public section
noncomputable section
open Real List
namespace Waterman

variable {x y z w : Word} {m n : ℕ} {μ ν : Law Word} {s c : ℝ}

def extractBits (b : Bool) : Word → Word → Word
  | a::z, x::xs => if a = b then x::extractBits b z xs else extractBits b z xs
  | _, _ => []

def scatter : Word → Word → Word → Word
  | [], _, _ => []
  | false::z, x, y => x.headD false :: scatter z x.tail y
  | true::z, x, y => y.headD false :: scatter z x y.tail

def refresh (z x : Word) : Law Word :=
  (U (z.count true)).map (scatter z (extractBits false z x))

theorem extract_len (b : Bool) (h : x.length = z.length) :
    (extractBits b z x).length = z.count b := by
  induction z generalizing x with
  | nil => cases x <;> simp [extractBits]
  | cons a z ih =>
    cases x with
    | nil => simp at h
    | cons u x =>
      cases a <;> cases b <;> simp [extractBits,ih (Nat.succ.inj h)]

theorem count_both (z : Word) : z.count false + z.count true = z.length := by
  induction z with
  | nil => simp
  | cons b z ih => cases b <;> simp <;> omega

theorem scatter_extract (h : x.length = z.length) :
    scatter z (extractBits false z x) (extractBits true z x) = x := by
  induction z generalizing x with
  | nil => simp at h; simp [h,scatter]
  | cons a z ih =>
    cases x with
    | nil => simp at h
    | cons u x =>
      cases a <;> simp [scatter,extractBits,ih (Nat.succ.inj h)]

theorem ham_scatter (z w : Word) (hx : x.length = z.count true) (hy : y.length = z.count true) :
    ham (scatter z w x) (scatter z w y) = ham x y := by
  induction z generalizing w x y with
  | nil =>
    simp at hx hy
    simp [hx,hy,scatter]
  | cons b z ih =>
    cases b with
    | false =>
      simp at hx hy
      simp [scatter,ham,ih w.tail hx hy]
    | true =>
      cases x <;> cases y <;> simp [scatter,ham] at hx hy ⊢
      rw [ih w hx hy]

theorem Moves.scatter (h : Moves s μ ν c) (z w : Word) (hx : μ.Count (z.count true))
    (hy : ν.Count (z.count true)) :
    Moves s (μ.map (Waterman.scatter z w)) (ν.map (Waterman.scatter z w)) c := by
  obtain ⟨C,hC,h⟩ := h
  refine ⟨_,hC.map _ _,?_⟩
  rw [Law.E_map]
  have he := C.E_congr (fun p hp ↦ ham_scatter z w (hx _ (hC.left hp)) (hy _ (hC.right hp)))
  exact (congrArg (s * ·) he).trans_le h

theorem transport_refresh (h : μ.Count z.length) (s : ℝ) :
    Moves s μ (μ.bind (refresh z)) (z.length*log 2 - μ.H + s^2*(z.count true)/8) := by
  let Q := μ.map fun x ↦ (extractBits false z x,extractBits true z x)
  let P := Q.map Prod.fst
  have hm (p : Input) (hp : p ∈ Q.supp) :
      p.1.length = z.count false ∧ p.2.length = z.count true := by
    obtain ⟨x,hx,rfl⟩ := (Law.mem_map _).mp hp
    exact ⟨extract_len _ (h x hx),extract_len _ (h x hx)⟩
  have hl (w : Word) (hw : w ∈ P.supp) : (Q.kernel w).Count (z.count true) :=
    fun x hx ↦ (hm (w,x) ((Law.mem_kernel hw).mp hx)).2
  let F := fun w ↦ (Q.kernel w).map (scatter z w)
  let G := fun w ↦ (U (z.count true)).map (scatter z w)
  let e := fun w ↦ (z.count true:ℝ)*log 2 - (Q.kernel w).H + s^2*z.count true/8
  have ht : Moves s (P.bind F) (P.bind G) (P.E e) :=
    Moves.bind fun w hw ↦ (transport (hl w hw) s).scatter z w (hl w hw) (fun _ hx ↦ mem_U.mp hx)
  have he : P.bind F = μ := by
    ext f
    rw [Law.E_bind]
    refine Eq.trans (Q.E_kernel (fun w y ↦ f (scatter z w y))) ?_
    exact μ.E_congr fun x hx ↦ congrArg f (scatter_extract (h x hx))
  have hg : P.bind G = μ.bind (refresh z) := by ext; rfl
  rw [he,hg] at ht
  apply ht.mono
  have hh : Q.H = μ.H := μ.H_map_eq _ (fun p ↦ scatter z p.1 p.2)
    (fun _ hx ↦ scatter_extract (h _ hx))
  have hp : P.H ≤ z.count false*log 2 := by
    apply H_fixed
    intro w hw
    obtain ⟨p,hp,rfl⟩ := (Law.mem_map _).mp hw
    exact (hm _ hp).1
  have hk : P.E (fun w ↦ (Q.kernel w).H) = Q.H - P.H := Q.H_given
  unfold e
  rw [Law.E_add,Law.E_sub,Law.E_const,Law.E_const,hk,hh,← count_both z,Nat.cast_add]
  linarith

/-- Joint law here is in mask, word order. -/
theorem transport_random_mask (P : Law Input) (h : P.map Prod.snd = U m)
    (hl : ∀ p ∈ P.supp, p.1.length = m) (s : ℝ) :
    Moves s (U m) (P.bind fun p ↦ refresh p.1 p.2)
      (P.info + s^2*P.E (fun p ↦ (p.1.count true:ℝ))/8) := by
  let Q := P.map Prod.fst
  have ht (z : Word) (hz : z ∈ Q.supp) : z.length = m := by
    obtain ⟨p,hp,rfl⟩ := (Law.mem_map _).mp hz
    exact hl _ hp
  have hm (z : Word) (hz : z ∈ Q.supp) : (P.kernel z).Count z.length := by
    intro x hx
    rw [ht z hz]
    have he := Law.map_mem ((Law.mem_kernel hz).mp hx) Prod.snd
    rw [h] at he
    exact mem_U.mp he
  let G := fun z ↦ (P.kernel z).bind (refresh z)
  let e := fun z : Word ↦ (m:ℝ)*log 2 - (P.kernel z).H + s^2*z.count true/8
  have he : Moves s (Q.bind P.kernel) (Q.bind G) (Q.E e) := by
    apply Moves.bind
    intro z hz
    have hd := transport_refresh (hm z hz) s
    rwa [ht z hz] at hd
  have eq : Q.bind G = P.bind fun p ↦ refresh p.1 p.2 := by
    ext f
    exact P.E_kernel (fun z x ↦ (refresh z x).E f)
  have hv : Q.bind P.kernel = U m := P.bind_kernel.trans h
  rw [hv,eq] at he
  apply he.mono
  unfold e Q
  rw [Law.E_add,Law.E_sub,Law.E_const,Law.H_given,Law.E_div,Law.mul_E,Law.E_map,
    Law.info,h,H_U]
  linarith

end Waterman
