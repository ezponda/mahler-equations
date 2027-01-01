import CandidateII.Mixed.ConstWitt
import Core.Fiber164

/-!
# Genericity of the constant system on all Witt levels (Article II, Lemma `mixed:diffgen`)

`X i ∈ W(E)` is any solution of `X_{m,j} = û_m δ_{j,1} + τ(L X)_{m,j}` (the printed `X = Φ_c(σX)`)
whose level-zero coordinates are the reductions `Y` of power series and whose level-zero input is
`Θ_{0,1}(x^m)`. `const_witt_generic`: all Witt coordinates of all `X_{m,j}`, at all sites
`m ∈ M` and all levels, are algebraically independent over `Ω`. This is Lemma 5.10, on all levels
instead of the truncated lengths `N_m`.

The six inputs of `graded_generic` are proved separately (`const_shift0`, `const_shift`,
`const_motion_mem`, `const_dense`, `const_band`, `const_total`), for reuse in the joint system.
-/

set_option autoImplicit false

noncomputable section
namespace CandidateII.Mixed

open WittVector II155

/-- A subgroup of a finite product of truncated Witt groups that is dense at level zero is dense
(Lemma `norm:wittsub`, stable `II107.wittSubgroup`, for any finite index type). -/
theorem witt_dense {l : ℕ} [hp : Fact l.Prime] {I : Type} [Fintype I] {Ω : Type} [Field Ω]
    [IsAlgClosed Ω] [CharP Ω l] (n : I → ℕ) (pos : ∀ i, 0 < n i)
    (H : AddSubgroup (∀ i, TruncatedWittVector l (n i) Ω))
    (d : ∀ P : MvPolynomial I Ω,
      (∀ x ∈ H, MvPolynomial.eval (fun i => TruncatedWittVector.coeff ⟨0, pos i⟩ (x i)) P = 0) →
        P = 0)
    (P : MvPolynomial (Σ i, Fin (n i)) Ω)
    (h : ∀ x ∈ H, MvPolynomial.eval (fun k => TruncatedWittVector.coeff k.2 (x k.1)) P = 0) :
    P = 0 := by
  classical
  let e := Fintype.equivFin I
  let s : II150.Columns l (RingHom.id ℚ_[l]) (fun _ : Unit => Unit) :=
    { count := Fintype.card I
      block := fun _ => ⟨(), ()⟩
      site := fun _ => 1
      order := fun _ => 0
      vpos := fun _ => 0
      wpos := fun _ => 0
      len := fun i => n (e.symm i)
      pos := fun _ => Nat.one_pos
      raw := fun _ _ _ => 0
      dim := Fintype.card (Σ i, Fin (n (e.symm i)))
      index := (Fintype.equivFin _).symm }
  let ρ : (∀ i, TruncatedWittVector l (n i) Ω) →+ II169.GW s Ω :=
    AddMonoidHom.mk' (fun x i => x (e.symm i)) fun _ _ => rfl
  let ψ : Fin s.dim ≃ Σ i, Fin (n i) :=
    s.index.trans (Equiv.sigmaCongrLeft (β := fun i => Fin (n i)) e.symm)
  have key : ∀ x, II169.dec s (ρ x) = (fun k => TruncatedWittVector.coeff k.2 (x k.1)) ∘ ψ :=
    fun _ => rfl
  have D := II169.subgroupDense s (fun i => pos (e.symm i)) (H.map ρ) (by
    intro Q hQ
    apply MvPolynomial.rename_injective _ e.symm.injective
    rw [map_zero]
    apply d
    intro x hx
    rw [MvPolynomial.eval_rename]
    have h1 := hQ (ρ x) ⟨x, hx, rfl⟩
    rw [← h1]
    congr 2
    funext i
    change _ = (II150.vec s (II169.dec s (ρ x)) i).coeff 0
    rw [II150.vec, WittVector.coeff_mk, dite_eq_left (show 0 < s.len i from pos (e.symm i)), key]
    exact congrArg (fun z : Σ i, Fin (s.len i) => TruncatedWittVector.coeff
      (Equiv.sigmaCongrLeft (β := fun i => Fin (n i)) e.symm z).2
      (x (Equiv.sigmaCongrLeft (β := fun i => Fin (n i)) e.symm z).1))
      (s.index.apply_symm_apply ⟨i, ⟨0, pos (e.symm i)⟩⟩).symm)
  apply MvPolynomial.rename_injective _ ψ.symm.injective
  rw [map_zero]
  apply D
  rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
  rw [MvPolynomial.eval_rename, key, Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id]
  exact h x hx

variable {𝕜 : Type} [Field 𝕜] [IsAlgClosed 𝕜] {l q : ℕ} [hp : Fact l.Prime] [CharP 𝕜 l]
  [CharP (O 𝕜) l] {M : Type} {r : ℕ} (w : Setup 𝕜 q) (S : ConstWeights l 𝕜 M r)

/-- Rank `0` is Witt level zero. -/
def grk (k : CKey M r) : ℕ := if k.2 = 0 then 0 else crk k

theorem crk_ge {k : CKey M r} (h : k.2 ≠ 0) : r ≤ crk k :=
  not_lt.mp fun H => h ((crk_lt_iff k).mp H)

theorem grk_eq_zero {k : CKey M r} : grk k = 0 ↔ k.2 = 0 := by
  unfold grk
  by_cases h : k.2 = 0
  · simp [h]
  · have h1 := crk_ge h
    have h2 := k.1.2.isLt
    simp only [h, ite_false, iff_false]
    omega

theorem grk_of_ne {k : CKey M r} (h : k.2 ≠ 0) : grk k = crk k := ite_eq_right h

theorem grk_lt {i k : CKey M r} (hk : k.2 ≠ 0) (h : crk i < crk k) : grk i < grk k := by
  by_cases hi : i.2 = 0
  · rw [grk_eq_zero.mpr hi]
    exact Nat.pos_of_ne_zero fun e => hk (grk_eq_zero.mp e)
  · rwa [grk_of_ne hi, grk_of_ne hk]

theorem crk_le_of_grk {i k : CKey M r} (hk : k.2 ≠ 0) (h : grk i ≤ grk k) : crk i ≤ crk k := by
  by_cases hi : i.2 = 0
  · exact ((crk_lt_iff i).mpr hi).le.trans (crk_ge hk)
  · rwa [grk_of_ne hi, grk_of_ne hk] at h

/-- The coordinate `k` of `X +_W g`. -/
def Zc (X : M × Fin r → WittVector l (E 𝕜)) (g : CG l 𝕜 M r) (k : CKey M r) : E 𝕜 :=
  (X k.1 + WittVector.map (inc 𝕜) (g k.1)).coeff k.2

section Glob
variable (X : M × Fin r → WittVector l (E 𝕜))

omit [IsAlgClosed 𝕜] [CharP 𝕜 l] [CharP (O 𝕜) l] in
theorem const_shift0 (i : CKey M r) (h0 : grk i = 0) (h : CG l 𝕜 M r) :
    (fun x => Zc X (x + h) i) ∈ polyIn (inc 𝕜) (Zc X) {i | grk i = 0} := by
  have hi := grk_eq_zero.mp h0
  have e : (fun x => Zc X (x + h) i) =
      (fun x => Zc X x i) + fun _ => inc 𝕜 ((h i.1).coeff 0) := by
    funext x
    simp only [Zc, Pi.add_apply, hi, map_add, ← add_assoc]
    rw [add_coeff_zero, map_coeff]
  rw [e]
  exact add_mem (coord_mem_polyIn h0) (const_mem_polyIn _)

omit [IsAlgClosed 𝕜] [CharP 𝕜 l] in
theorem const_shift (k : CKey M r) (hk : 0 < grk k) (h : CG l 𝕜 M r) :
    (fun x => Zc X (x + h) k - Zc X x k) ∈ polyIn (inc 𝕜) (Zc X) {i | grk i < grk k} := by
  have hk2 : k.2 ≠ 0 := fun e => hk.ne' (grk_eq_zero.mpr e)
  have : CharP (E 𝕜) l := charP_of_injective_ringHom (inc 𝕜).injective l
  have H := shift_fun (A := polyIn (inc 𝕜) (Zc X) {i | grk i < grk k})
    (fun x : CG l 𝕜 M r => X k.1 + WittVector.map (inc 𝕜) (x k.1)) (WittVector.map (inc 𝕜) (h k.1))
    k.2 (fun i hi => coord_mem_polyIn (Z := Zc X) (k := (k.1, i)) (grk_lt hk2 (crk_level hi)))
    (fun i => by
      simp only [map_coeff]
      exact const_mem_polyIn _)
  convert H using 1
  funext x
  simp only [Zc, Pi.add_apply, map_add, add_assoc]

end Glob

/-- The input of the constant system: the first unit column. -/
def cvec (u : M → WittVector l (O 𝕜)) (i : M × Fin r) : WittVector l (O 𝕜) :=
  if i.2.val = 0 then u i.1 else 0

section Motion
variable (X : M × Fin r → WittVector l (E 𝕜)) (u : M → WittVector l (O 𝕜))
  (eq : ∀ i, X i = WittVector.map (inc 𝕜) (cvec u i) +
    WittVector.map w.a.τ.toRingHom (Lop S ((inc 𝕜).comp w.world.c) X i))

include eq in
omit [IsAlgClosed 𝕜] [CharP 𝕜 l] [CharP (O 𝕜) l] in
/-- The equation of the translated tuple. -/
theorem translated_eq (g : CG l 𝕜 M r) (i : M × Fin r) :
    WittVector.map w.a.τ.symm.toRingHom (X i + WittVector.map (inc 𝕜) (Fc w S g i)) =
      WittVector.map (inc 𝕜) (WittVector.map w.σ.symm.toRingHom (cvec u i)) +
        Lop S ((inc 𝕜).comp w.world.c) (fun k => X k + WittVector.map (inc 𝕜) (g k)) i := by
  have t1 : ∀ z, w.a.τ.symm (inc 𝕜 z) = inc 𝕜 (w.σ.symm z) := by
    intro z
    rw [RingEquiv.symm_apply_eq, ← w.comm, w.σ.apply_symm_apply]
  have e1 : ∀ v : WittVector l (O 𝕜), WittVector.map w.a.τ.symm.toRingHom (WittVector.map (inc 𝕜) v) =
      WittVector.map (inc 𝕜) (WittVector.map w.σ.symm.toRingHom v) := by
    intro v
    ext n
    simp only [map_coeff]
    exact t1 _
  have e2 : ∀ v : WittVector l (E 𝕜),
      WittVector.map w.a.τ.symm.toRingHom (WittVector.map w.a.τ.toRingHom v) = v := by
    intro v
    ext n
    simp only [map_coeff]
    exact w.a.τ.symm_apply_apply _
  have e3 : ∀ v : WittVector l (O 𝕜),
      WittVector.map w.σ.symm.toRingHom (WittVector.map w.σ.toRingHom v) = v := by
    intro v
    ext n
    simp only [map_coeff]
    exact w.σ.symm_apply_apply _
  have e4 : (w.σ.symm.toRingHom).comp w.world.c = w.world.c := by
    ext c
    change w.σ.symm (w.world.c c) = _
    rw [RingEquiv.symm_apply_eq, sfix]
  rw [Lop_add, map_add]
  conv_lhs => rw [eq i]
  rw [map_add, e1, e2, e1, Fc_apply, Lop_map, Lop_map, e4]
  simp only [e3]
  rw [add_assoc]

include eq in
omit [IsAlgClosed 𝕜] [CharP 𝕜 l] in
/-- The motion of the coordinate `k` modulo any ring of functions that contains the constants, the
lower levels and the predecessor. -/
theorem const_motion_mem (A : Subring (CG l 𝕜 M r → E 𝕜)) (hA : ∀ a : O 𝕜, (fun _ => inc 𝕜 a) ∈ A)
    (k : CKey M r) (low : ∀ i, ∀ n < k.2, (fun x => Zc X x (i, n)) ∈ A)
    (pre : ∀ j, cpar k.1 = some j → (fun x => Zc X x (j, k.2)) ∈ A) :
    (fun x => w.a.τ.symm (Zc X (Fc w S x) k) -
      inc 𝕜 (w.world.c ((S.a k.1.2).coeff 0 ^ l ^ k.2)) * Zc X x k -
      inc 𝕜 (w.world.c ((S.b k.1.2).coeff 0 ^ l ^ k.2)) * Zc X x k ^ l) ∈ A := by
  have : CharP (E 𝕜) l := charP_of_injective_ringHom (inc 𝕜).injective l
  have H := Lop_fun S (A := A) ((inc 𝕜).comp w.world.c) (fun c => hA _)
    (fun (x : CG l 𝕜 M r) i => X i + WittVector.map (inc 𝕜) (x i))
    (WittVector.map (inc 𝕜) (WittVector.map w.σ.symm.toRingHom (cvec u k.1)))
    (fun n => by
      simp only [map_coeff]
      exact hA _) k.2 k.1 low pre
  convert H using 1
  funext x
  have h := congrArg (fun z => z.coeff k.2) (translated_eq w S X u eq x k.1)
  rw [← h, map_coeff]
  rfl

include eq in
omit [IsAlgClosed 𝕜] [CharP 𝕜 l] in
theorem const_motion0 (i : CKey M r) (h0 : grk i = 0) :
    (fun x => w.a.τ.symm (Zc X (Fc w S x) i)) ∈ polyIn (inc 𝕜) (Zc X) {i | grk i = 0} := by
  have hi := grk_eq_zero.mp h0
  have co : (fun x => Zc X x i) ∈ polyIn (inc 𝕜) (Zc X) {i | grk i = 0} := coord_mem_polyIn h0
  have H := const_motion_mem w S X u eq (polyIn (inc 𝕜) (Zc X) {i | grk i = 0}) const_mem_polyIn i
    (fun j n hn => absurd hn (by rw [hi]; exact Nat.not_lt_zero n))
    (fun j _ => coord_mem_polyIn (Z := Zc X) (k := (j, i.2)) (grk_eq_zero.mpr hi))
  have H2 := add_mem (add_mem H (mul_mem (const_mem_polyIn
    (w.world.c ((S.a i.1.2).coeff 0 ^ l ^ i.2))) co)) (mul_mem (const_mem_polyIn
    (w.world.c ((S.b i.1.2).coeff 0 ^ l ^ i.2))) (pow_mem co l))
  convert H2 using 1
  funext x
  simp only [Pi.add_apply, Pi.mul_apply, Pi.pow_apply]
  ring

include eq in
omit [IsAlgClosed 𝕜] [CharP 𝕜 l] in
theorem const_motion (k : CKey M r) (hk : 0 < grk k) : ∃ a b : O 𝕜, b ≠ 0 ∧
    (fun x => w.a.τ.symm (Zc X (Fc w S x) k) - inc 𝕜 a * Zc X x k - inc 𝕜 b * Zc X x k ^ l) ∈
      polyIn (inc 𝕜) (Zc X) {i | grk i < grk k} := by
  have hk2 : k.2 ≠ 0 := fun e => hk.ne' (grk_eq_zero.mpr e)
  refine ⟨_, _, (map_ne_zero w.world.c).mpr (pow_ne_zero _ (S.b0 k.1.2)),
    const_motion_mem w S X u eq _ const_mem_polyIn k
      (fun i n hn => coord_mem_polyIn (Z := Zc X) (k := (i, n)) (grk_lt hk2 (crk_level hn)))
      fun j hj => coord_mem_polyIn (Z := Zc X) (k := (j, k.2)) (grk_lt hk2 (crk_pred hj k.2))⟩

end Motion

/-- The level-zero projection. -/
def cproj : CG l 𝕜 M r →+ (M × Fin r → O 𝕜) :=
  AddMonoidHom.mk' (fun g i => (g i).coeff 0) fun x y => funext fun i => add_coeff_zero (x i) (y i)

end CandidateII.Mixed
