import CandidateII.Local.ResidualTests
import Core.Head161
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.Algebra.Polynomial.Module.AEval
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# The matrix criterion for (R3) (Article II, Section 2, `loc:add`)

Notation of `ResidualTests`. `h_j = X^j / R`, `N < j ≤ deg R + N`, with `N` the bound `N_pol` of (R3). After clearing a
common denominator, `U`, `V`, `W` are matrices over `F_ℓ` whose columns are the coefficients of
`h_j - A h_j(X^q)`, `B h_j(X^{qℓ})` and `ḡ_i`.

* `frobenius_rank`: for a matrix `M(Z)` over `F_ℓ[Z]`, the additive map `M(Fr)`, `Fr(c) = c^ℓ`, has trivial kernel on
  `C^n` exactly when `M(Z)` has full column rank at every `Z ∈ C^×`.
* `denominator_over`: `R` has coefficients in `F_ℓ`, because `Y` is stable under `Fr`.
* `R3_matrix`: **(R3) holds exactly when `[U - Z V | -W]` has full column rank at every `Z ∈ C^×`.**
* `cleared_exists`: such matrices exist.

Difference: none. `G c` is finite: the inputs of the article form a finite list. No external input.
-/

set_option autoImplicit false

noncomputable section
namespace CandidateII.Local.Residual
open II106 Polynomial Finset
open scoped Classical

/-! ## Matrices over `F[Z]` -/

section Smith
variable {F : Type} [Field F] {κ : Type}

/-- Smith normal form, as a statement on homomorphisms to all modules. -/
theorem smith [Finite κ] (S : Submodule F[X] (κ → F[X])) : ∃ d : κ → F[X], ∀ (E : Type) [AddCommGroup E] [Module F[X] E],
    (∀ φ : (κ → F[X]) →ₗ[F[X]] E, S ≤ LinearMap.ker φ → φ = 0) ↔ ∀ k, ∀ e : E, d k • e = 0 → e = 0 := by
  obtain ⟨n, ⟨bM, bN, f, a, snf⟩⟩ := S.smithNormalForm (Pi.basisFun F[X] κ)
  let d : κ → F[X] := fun k => if h : ∃ i, f i = k then a h.choose else 0
  have dv (i : Fin n) : d (f i) = a i := by
    have h : ∃ i', f i' = f i := ⟨i, rfl⟩
    have e : d (f i) = a h.choose := dite_eq_left h
    rw [e, f.injective h.choose_spec]
  refine ⟨d, fun E _ _ => ⟨fun H k e he => ?_, fun H φ hφ => ?_⟩⟩
  · let φ := bM.constr F[X] (fun k' => if k' = k then e else 0)
    have hv (k' : κ) : φ (bM k') = if k' = k then e else 0 := bM.constr_basis _ _ _
    have h0 : φ = 0 := by
      refine H φ fun x hx => ?_
      have z : φ ∘ₗ S.subtype = 0 := bN.ext fun i => by
        rw [LinearMap.comp_apply, Submodule.subtype_apply, snf i, map_smul, hv, LinearMap.zero_apply]
        split
        · next h => rw [← dv i, h, he]
        · exact smul_zero _
      exact LinearMap.congr_fun z ⟨x, hx⟩
    have := hv k
    rw [h0, ite_eq_left rfl] at this
    exact this.symm
  · refine bM.ext fun k => H k _ ?_
    by_cases h : ∃ i, f i = k
    · obtain ⟨i, rfl⟩ := h
      rw [dv, ← map_smul, ← snf i]
      exact hφ (bN i).property
    · have e : d k = 0 := dite_eq_right h
      rw [e, zero_smul]

/-- For a matrix over `F[Z]` the kernels of its values at the `F`-linear maps of `C` are governed by one diagonal. -/
theorem kernel_iff {μ : Type} [Fintype κ] (M : Matrix μ κ F[X]) (C : Type) [Field C] [Algebra F C] :
    ∃ d : κ → F[X], ∀ φ : C →ₗ[F] C,
      (∀ x : κ → C, (∀ r, ∑ k, aeval φ (M r k) (x k) = 0) → x = 0) ↔ ∀ k, ∀ c : C, aeval φ (d k) c = 0 → c = 0 := by
  obtain ⟨d, hd⟩ := smith (Submodule.span F[X] (Set.range fun r => M r))
  refine ⟨d, fun φ => ?_⟩
  have key := hd (Module.AEval' φ)
  let o := Module.AEval'.of φ
  have sm (p : F[X]) (c : C) : p • o c = o (aeval φ p c) := (Module.AEval.of_aeval_smul φ p c).symm
  let b := Pi.basisFun F[X] κ
  let ψ : (κ → C) → (κ → F[X]) →ₗ[F[X]] Module.AEval' φ := fun x => b.constr F[X] fun k => o (x k)
  have ψb (x : κ → C) (k : κ) : ψ x (b k) = o (x k) := b.constr_basis _ _ _
  have ψv (x : κ → C) (v : κ → F[X]) : ψ x v = o (∑ k, aeval φ (v k) (x k)) := by
    have e : v = ∑ k, v k • b k := (b.sum_equivFun v).symm
    conv_lhs => rw [e, map_sum]
    rw [map_sum]
    exact sum_congr rfl fun k _ => by rw [map_smul, ψb, sm]
  have diag : (∀ k, ∀ e : Module.AEval' φ, d k • e = 0 → e = 0) ↔ ∀ k, ∀ c : C, aeval φ (d k) c = 0 → c = 0 := by
    refine forall_congr' fun k => ⟨fun H c hc => ?_, fun H e he => ?_⟩
    · have := H (o c) (by rw [sm, hc, map_zero])
      exact o.injective (this.trans (map_zero o).symm)
    · obtain ⟨c, rfl⟩ := o.surjective e
      rw [sm] at he
      rw [H c (o.injective (he.trans (map_zero o).symm)), map_zero]
  rw [← diag, ← key]
  constructor
  · intro H χ hχ
    let x : κ → C := fun k => o.symm (χ (b k))
    have e : χ = ψ x := b.ext fun k => by rw [ψb, LinearEquiv.apply_symm_apply]
    have h0 : x = 0 := H x fun r => o.injective (by
      rw [map_zero, ← ψv x (M r), ← e]
      exact hχ (Submodule.subset_span ⟨r, rfl⟩))
    rw [e, h0]
    refine b.ext fun k => ?_
    rw [ψb, Pi.zero_apply, map_zero, LinearMap.zero_apply]
  · intro H x hx
    have h0 : ψ x = 0 := H _ (Submodule.span_le.mpr (by
      rintro _ ⟨r, rfl⟩
      change ψ x (M r) = 0
      rw [ψv, hx r, map_zero]))
    funext k
    have h1 := ψb x k
    rw [h0, LinearMap.zero_apply] at h1
    exact (o.injective ((map_zero o).trans h1)).symm

end Smith

/-- Full column rank. -/
theorem rank_full_iff {C μ κ : Type} [Field C] [Fintype μ] [Fintype κ] (M : Matrix μ κ C) :
    M.rank = Fintype.card κ ↔ ∀ x : κ → C, (∀ r, ∑ k, M r k * x k = 0) → x = 0 := by
  have h : M.rank + Module.finrank C (LinearMap.ker M.mulVecLin) = Fintype.card κ := by
    have := M.mulVecLin.finrank_range_add_finrank_ker
    rwa [Module.finrank_fintype_fun_eq_card] at this
  constructor
  · intro hr x hx
    have h0 : LinearMap.ker M.mulVecLin = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
    have : x ∈ LinearMap.ker M.mulVecLin := LinearMap.mem_ker.mpr (funext hx)
    rw [h0] at this
    exact (Submodule.mem_bot C).mp this
  · intro H
    have h0 : LinearMap.ker M.mulVecLin = ⊥ := (Submodule.eq_bot_iff _).mpr fun x hx =>
      H x fun r => congrFun (LinearMap.mem_ker.mp hx) r
    rw [h0, finrank_bot] at h
    omega

/-! ## Evaluation at the Frobenius -/

section Frobenius
variable (ℓ : ℕ) [hp : Fact ℓ.Prime] (C : Type) [Field C] [Algebra (ZMod ℓ) C] [CharP C ℓ]

/-- `Fr(c) = c^ℓ`, as an `F_ℓ`-linear map. -/
def fr : C →ₗ[ZMod ℓ] C := (frobenius C ℓ).toAddMonoidHom.toZModLinearMap ℓ

variable {ℓ C}

theorem fr_apply (c : C) : fr ℓ C c = c ^ ℓ := rfl

theorem fr_pow (i : ℕ) (c : C) : (fr ℓ C ^ i) c = c ^ ℓ ^ i := by
  induction i with
  | zero => rw [pow_zero, pow_zero, pow_one]; rfl
  | succ i ih => rw [pow_succ', Module.End.mul_apply, ih, fr_apply, ← pow_mul, ← pow_succ]

theorem aeval_fr (P : (ZMod ℓ)[X]) (c : C) :
    aeval (fr ℓ C) P c = ∑ i ∈ range (P.natDegree + 1), algebraMap (ZMod ℓ) C (P.coeff i) * c ^ ℓ ^ i := by
  rw [aeval_eq_sum_range, LinearMap.sum_apply]
  exact sum_congr rfl fun i _ => by rw [LinearMap.smul_apply, fr_pow, Algebra.smul_def]

/-- An additive polynomial of degree `> 1` with nonzero linear term has a nonzero zero. -/
theorem additive_root [IsAlgClosed C] {P : (ZMod ℓ)[X]} (h0 : P.coeff 0 ≠ 0) (hP : 0 < P.natDegree) :
    ∃ c : C, c ≠ 0 ∧ aeval (fr ℓ C) P c = 0 := by
  have two := hp.out.two_le
  have pos (i : ℕ) : 1 ≤ ℓ ^ i := Nat.one_le_pow _ _ (by omega)
  let Q : C[X] := ∑ i ∈ range (P.natDegree + 1), Polynomial.C (algebraMap (ZMod ℓ) C (P.coeff i)) * X ^ (ℓ ^ i - 1)
  have co (n : ℕ) (hn : n ≤ P.natDegree) : Q.coeff (ℓ ^ n - 1) = algebraMap (ZMod ℓ) C (P.coeff n) := by
    rw [finsetSum_coeff, sum_eq_single n]
    · rw [coeff_C_mul_X_pow, ite_eq_left rfl]
    · intro i _ hi
      rw [coeff_C_mul_X_pow, ite_eq_right]
      intro e
      have h1 := pos i
      have h2 := pos n
      exact hi (Nat.pow_right_injective two (show ℓ ^ i = ℓ ^ n by omega))
    · exact fun h => absurd (mem_range.mpr (by omega)) h
  have inj : Function.Injective (algebraMap (ZMod ℓ) C) := (algebraMap (ZMod ℓ) C).injective
  have top : Q.coeff (ℓ ^ P.natDegree - 1) ≠ 0 := by
    rw [co _ le_rfl]
    refine (map_ne_zero_iff _ inj).mpr ?_
    rw [coeff_natDegree, Ne, leadingCoeff_eq_zero]
    rintro rfl
    exact h0 (coeff_zero 0)
  have deg : Q.degree ≠ 0 := by
    intro e
    refine top (coeff_eq_zero_of_degree_lt ?_)
    rw [e]
    have : 2 ≤ ℓ ^ P.natDegree := two.trans (Nat.le_self_pow hP.ne' ℓ)
    exact_mod_cast (by omega : 0 < ℓ ^ P.natDegree - 1)
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_root Q deg
  refine ⟨c, ?_, ?_⟩
  · rintro rfl
    have h1 := co 0 (Nat.zero_le _)
    rw [pow_zero, Nat.sub_self, coeff_zero_eq_eval_zero, hc] at h1
    exact (map_ne_zero_iff _ inj).mpr h0 h1.symm
  · rw [aeval_fr]
    have e : ∑ i ∈ range (P.natDegree + 1), algebraMap (ZMod ℓ) C (P.coeff i) * c ^ ℓ ^ i = Q.eval c * c := by
      rw [eval_finsetSum, sum_mul]
      refine sum_congr rfl fun i _ => ?_
      rw [eval_mul, eval_C, eval_pow, eval_X, mul_assoc, pow_sub_one_mul (by have := pos i; omega)]
    have h1 : Q.eval c = 0 := hc
    rw [e, h1, zero_mul]

/-- One diagonal entry: `d(Fr)` is injective exactly when `d` has no zero in `C^×`. -/
theorem scalar_iff [IsAlgClosed C] (d : (ZMod ℓ)[X]) :
    (∀ c : C, aeval (fr ℓ C) d c = 0 → c = 0) ↔ ∀ z : C, z ≠ 0 → aeval z d ≠ 0 := by
  by_cases hd : d = 0
  · subst hd
    refine ⟨fun H => absurd (H 1 (by rw [map_zero, LinearMap.zero_apply])) one_ne_zero, fun H => ?_⟩
    exact absurd (map_zero _) (H 1 one_ne_zero)
  obtain ⟨P, e, ndvd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd d hd 0
  generalize d.rootMultiplicity 0 = n at e
  rw [map_zero, sub_zero] at e ndvd
  have h0 : P.coeff 0 ≠ 0 := fun h => ndvd (X_dvd_iff.mpr h)
  have inj : Function.Injective (algebraMap (ZMod ℓ) C) := (algebraMap (ZMod ℓ) C).injective
  have split (c : C) : aeval (fr ℓ C) d c = (aeval (fr ℓ C) P c) ^ ℓ ^ n := by
    rw [e, map_mul, map_pow, aeval_X, Module.End.mul_apply, fr_pow]
  constructor
  · intro H z hz h
    rw [e, map_mul, map_pow, aeval_X] at h
    have hPz := (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ hz)
    have deg : 0 < P.natDegree := by
      by_contra hn
      rw [eq_C_of_natDegree_eq_zero (by omega : P.natDegree = 0), aeval_C] at hPz
      exact (map_ne_zero_iff _ inj).mpr h0 hPz
    obtain ⟨c, hc, hc'⟩ := additive_root (C := C) h0 deg
    refine hc (H c ?_)
    rw [split, hc', zero_pow (pow_ne_zero _ hp.out.ne_zero)]
  · intro H c hc
    rw [split] at hc
    have hPc := pow_eq_zero_iff (pow_ne_zero _ hp.out.ne_zero) |>.mp hc
    have deg : P.natDegree = 0 := by
      by_contra hn
      obtain ⟨z, hz⟩ := IsAlgClosed.exists_aeval_eq_zero C P (fun h => hn (natDegree_eq_of_degree_eq_some h))
      have z0 : z ≠ 0 := by
        rintro rfl
        rw [aeval_def, eval₂_at_zero] at hz
        exact (map_ne_zero_iff _ inj).mpr h0 hz
      exact H z z0 (by rw [e, map_mul, hz, mul_zero])
    rw [aeval_fr, deg, zero_add, sum_range_one, pow_zero, pow_one] at hPc
    exact (mul_eq_zero.mp hPc).resolve_left ((map_ne_zero_iff _ inj).mpr h0)

/-- **The kernel of `M(Fr)` is trivial exactly when `M(Z)` has full column rank at every `Z ∈ C^×`.** -/
theorem frobenius_rank [IsAlgClosed C] {μ κ : Type} [Fintype μ] [Fintype κ] (M : Matrix μ κ (ZMod ℓ)[X]) :
    (∀ x : κ → C, (∀ r, ∑ k, aeval (fr ℓ C) (M r k) (x k) = 0) → x = 0) ↔
      ∀ z : C, z ≠ 0 → (M.map (aeval z)).rank = Fintype.card κ := by
  obtain ⟨d, hd⟩ := kernel_iff M C
  have lm (z : C) (p : (ZMod ℓ)[X]) (c : C) : aeval (Algebra.lmul (ZMod ℓ) C z) p c = aeval z p * c := by
    rw [aeval_algHom_apply]
    rfl
  have at_z (z : C) : (M.map (aeval z)).rank = Fintype.card κ ↔ ∀ k, aeval z (d k) ≠ 0 := by
    have h := hd (Algebra.lmul (ZMod ℓ) C z)
    simp only [lm] at h
    rw [rank_full_iff]
    refine h.trans (forall_congr' fun k => ⟨fun H e => ?_, fun H c hc => (mul_eq_zero.mp hc).resolve_left H⟩)
    exact one_ne_zero (H 1 (by rw [e, zero_mul]))
  rw [hd (fr ℓ C)]
  constructor
  · exact fun H z hz => (at_z z).mpr fun k => (scalar_iff (d k)).mp (H k) z hz
  · exact fun H k => (scalar_iff (d k)).mpr fun z hz => (at_z z).mp (H z hz) k

/-! ## Coefficients in `F_ℓ` -/

/-- `p` has coefficients in `F_ℓ`. -/
def Over (p : C[X]) : Prop := ∃ p₀ : (ZMod ℓ)[X], p = p₀.map (algebraMap (ZMod ℓ) C)

omit [CharP C ℓ] in
theorem Over.mul {p r : C[X]} (hp' : Over (ℓ := ℓ) p) (hr : Over (ℓ := ℓ) r) : Over (ℓ := ℓ) (p * r) := by
  obtain ⟨p₀, rfl⟩ := hp'
  obtain ⟨r₀, rfl⟩ := hr
  exact ⟨p₀ * r₀, (Polynomial.map_mul _).symm⟩

omit [CharP C ℓ] in
theorem fixed_over {c : C} (h : c ^ ℓ = c) : ∃ a : ZMod ℓ, algebraMap (ZMod ℓ) C a = c := by
  have two := hp.out.one_lt
  have h0 : (X ^ ℓ - X : C[X]) ≠ 0 := FiniteField.X_pow_card_sub_X_ne_zero C two
  let A : Finset C := univ.image (algebraMap (ZMod ℓ) C)
  have cardA : A.card = ℓ := by
    rw [card_image_of_injective _ (algebraMap (ZMod ℓ) C).injective, card_univ, ZMod.card]
  have sub : A ⊆ (X ^ ℓ - X : C[X]).roots.toFinset := by
    intro x hx
    obtain ⟨a, _, rfl⟩ := mem_image.mp hx
    rw [Multiset.mem_toFinset, mem_roots h0, IsRoot.def, eval_sub, eval_pow, eval_X, ← map_pow, ZMod.pow_card, sub_self]
  have le : (X ^ ℓ - X : C[X]).roots.toFinset.card ≤ A.card := by
    rw [cardA]
    refine (Multiset.toFinset_card_le _).trans ((card_roots' _).trans ?_)
    rw [FiniteField.X_pow_card_sub_X_natDegree_eq C two]
  have hc : c ∈ (X ^ ℓ - X : C[X]).roots.toFinset := by
    rw [Multiset.mem_toFinset, mem_roots h0, IsRoot.def, eval_sub, eval_pow, eval_X, h, sub_self]
  rw [← eq_of_subset_of_card_le sub le] at hc
  obtain ⟨a, _, e⟩ := mem_image.mp hc
  exact ⟨a, e⟩

theorem over_of_fixed {p : C[X]} (h : p.map (frobenius C ℓ) = p) : Over (ℓ := ℓ) p := by
  have H (n : ℕ) : ∃ a : ZMod ℓ, algebraMap (ZMod ℓ) C a = p.coeff n := fixed_over (by
    have := congrArg (fun r => r.coeff n) h
    rwa [coeff_map] at this)
  choose a ha using H
  refine ⟨∑ n ∈ range (p.natDegree + 1), Polynomial.C (a n) * X ^ n, ?_⟩
  rw [Polynomial.map_sum]
  conv_lhs => rw [as_sum_range_C_mul_X_pow p]
  exact sum_congr rfl fun n _ => by rw [Polynomial.map_mul, Polynomial.map_pow, map_X, map_C, ha]

theorem Over.fixed {p : C[X]} (h : Over (ℓ := ℓ) p) : p.map (frobenius C ℓ) = p := by
  obtain ⟨p₀, rfl⟩ := h
  rw [Polynomial.map_map]
  exact congrArg (fun φ => p₀.map φ) (RingHom.ext_zmod _ _)

omit [CharP C ℓ] in
/-- `p(X)^ℓ = p(X^ℓ)` over `F_ℓ`. -/
theorem Over.pow {p : C[X]} (h : Over (ℓ := ℓ) p) : p ^ ℓ = expand C ℓ p := by
  obtain ⟨p₀, rfl⟩ := h
  rw [← Polynomial.map_pow, ← ZMod.expand_card, map_expand]

theorem Over.root {p : C[X]} (h : Over (ℓ := ℓ) p) {y : C} (hy : p.eval y = 0) : p.eval (y ^ ℓ) = 0 := by
  have e : (p.map (frobenius C ℓ)).eval (frobenius C ℓ y) = frobenius C ℓ (p.eval y) := by
    rw [eval_map, eval₂_at_apply]
  rw [h.fixed, hy, map_zero] at e
  exact e

/-- The poles of a quotient of polynomials over `F_ℓ` are stable under `Fr`. -/
theorem pole_stable {a b : C[X]} (ha : Over (ℓ := ℓ) a) (hb : Over (ℓ := ℓ) b) (b0 : b ≠ 0) {y : C}
    (hy : (rf a / rf b).denom.eval y = 0) : (rf a / rf b).denom.eval (y ^ ℓ) = 0 := by
  set x := rf a / rf b with hx
  have cross : x.num * b = a * x.denom := by
    refine rf_inj ?_
    have h1 : rf x.num / rf x.denom = rf a / rf b := num_denom x
    rw [div_eq_div_iff (rf_ne x.denom_ne_zero) (rf_ne b0)] at h1
    simp only [rf_eq, map_mul] at h1 ⊢
    exact h1
  let n' := x.num.map (frobenius C ℓ)
  let d' := x.denom.map (frobenius C ℓ)
  have cross' : n' * b = a * d' := by
    have := congrArg (Polynomial.map (frobenius C ℓ)) cross
    rwa [Polynomial.map_mul, Polynomial.map_mul, ha.fixed, hb.fixed] at this
  have e : n' * x.denom = x.num * d' := by
    refine mul_right_cancel₀ b0 ?_
    linear_combination x.denom * cross' - d' * cross
  have cop : IsCoprime d' n' := (x.isCoprime_num_denom.map (mapRingHom (frobenius C ℓ))).symm
  have dvd : d' ∣ x.denom := cop.dvd_of_dvd_mul_left (e ▸ Dvd.intro_left _ rfl)
  refine eval_eq_zero_of_dvd_of_eval_eq_zero dvd ?_
  change (x.denom.map (frobenius C ℓ)).eval (frobenius C ℓ y) = 0
  rw [eval_map, eval₂_at_apply, hy, map_zero]

/-- If `Σ` is stable under `Fr`, the denominator `R` has coefficients in `F_ℓ`. -/
theorem denominator_over {S : Finset C} (hS : ∀ s ∈ S, s ^ ℓ ∈ S) (q J N : ℕ) :
    Over (ℓ := ℓ) (denominator (orbitSet S q J) N) := by
  refine over_of_fixed ?_
  set Y := orbitSet S q J with hY
  have stable : ∀ y ∈ Y, y ^ ℓ ∈ Y := by
    intro y hy
    obtain ⟨⟨s, i⟩, h1, rfl⟩ := mem_image.mp hy
    refine mem_image.mpr ⟨(s ^ ℓ, i), mem_product.mpr ⟨hS s (mem_product.mp h1).1, (mem_product.mp h1).2⟩, ?_⟩
    change (s ^ ℓ) ^ q ^ i = (s ^ q ^ i) ^ ℓ
    rw [← pow_mul, ← pow_mul, mul_comm]
  have inj : Function.Injective fun y : C => y ^ ℓ := frobenius_inj C ℓ
  have im : Y.image (fun y => y ^ ℓ) = Y := eq_of_subset_of_card_le (fun z hz => by
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hz
    exact stable y hy) (card_image_of_injective _ inj).ge
  rw [denominator, Polynomial.map_mul, Polynomial.map_pow, map_X, Polynomial.map_prod]
  congr 1
  conv_rhs => rw [← im, prod_image fun _ _ _ _ h => inj h]
  refine prod_congr rfl fun y _ => ?_
  rw [Polynomial.map_pow, Polynomial.map_sub, map_X, map_C]
  rfl

end Frobenius

/-! ## The matrix of (R3) -/

section R3
variable {C : Type} [Field C] {ℓ q : ℕ} [hp : Fact ℓ.Prime] [Algebra (ZMod ℓ) C] {I : Type} {G : I → Type}
    (t : Data ℓ q I G) (c : I)

/-- `h_j = X^j / R`. -/
def basisFn (R : C[X]) (j : ℕ) : RatFunc C := rf (X ^ j) / rf R

/-- The polynomial whose coefficients are a column of a matrix over `F_ℓ`. -/
def column {m : ℕ} {κ : Type} (U : Matrix (Fin m) κ (ZMod ℓ)) (k : κ) : C[X] :=
  ∑ r : Fin m, Polynomial.C (algebraMap (ZMod ℓ) C (U r k)) * X ^ r.val

/-- `U`, `V`, `W` are the coefficient matrices of `h_j - A h_j(X^q)`, `B h_j(X^{qℓ})`, `ḡ_i` after multiplication by a
common denominator `E`. -/
structure Cleared (R : C[X]) (N : ℕ) {m : ℕ} (U V : Matrix (Fin m) (Ioc N (R.natDegree + N)) (ZMod ℓ))
    (W : Matrix (Fin m) (G c) (ZMod ℓ)) (E : C[X]) : Prop where
  ne : E ≠ 0
  U_eq : ∀ j, rf E * (basisFn R j.val - rf (red C (t.A c)) * sig q (basisFn R j.val)) = rf (column U j)
  V_eq : ∀ j, rf E * (rf (red C (t.B c)) * sig (q * ℓ) (basisFn R j.val)) = rf (column V j)
  W_eq : ∀ i, rf E * input t c C i = rf (column W i)

/-- `M(Z) = [U - Z V | -W]`. -/
def pencil {m : ℕ} {κ γ : Type} (U V : Matrix (Fin m) κ (ZMod ℓ)) (W : Matrix (Fin m) γ (ZMod ℓ)) (Z : C) :
    Matrix (Fin m) (κ ⊕ γ) C :=
  Matrix.fromCols (U.map (algebraMap (ZMod ℓ) C) - Z • V.map (algebraMap (ZMod ℓ) C)) (-W.map (algebraMap (ZMod ℓ) C))

/-- The same matrix over `F_ℓ[Z]`. -/
def pencilPoly {m : ℕ} {κ γ : Type} (U V : Matrix (Fin m) κ (ZMod ℓ)) (W : Matrix (Fin m) γ (ZMod ℓ)) :
    Matrix (Fin m) (κ ⊕ γ) (ZMod ℓ)[X] :=
  Matrix.fromCols (Matrix.of fun r k => Polynomial.C (U r k) - Polynomial.C (V r k) * X)
    (Matrix.of fun r k => -Polynomial.C (W r k))

theorem pencilPoly_eval {m : ℕ} {κ γ : Type} (U V : Matrix (Fin m) κ (ZMod ℓ)) (W : Matrix (Fin m) γ (ZMod ℓ)) (Z : C) :
    (pencilPoly U V W).map (aeval Z) = pencil U V W Z := by
  ext r k
  rcases k with k | k
  · change aeval Z (Polynomial.C (U r k) - Polynomial.C (V r k) * X) =
      algebraMap (ZMod ℓ) C (U r k) - Z * algebraMap (ZMod ℓ) C (V r k)
    rw [map_sub, map_mul, aeval_C, aeval_C, aeval_X, mul_comm Z]
  · change aeval Z (-Polynomial.C (W r k)) = -algebraMap (ZMod ℓ) C (W r k)
    rw [map_neg, aeval_C]

theorem rf_sum {ι : Type} (s : Finset ι) (f : ι → C[X]) : rf (∑ i ∈ s, f i) = ∑ i ∈ s, rf (f i) := map_sum _ _ _

theorem rf_mul (a b : C[X]) : rf (a * b) = rf a * rf b := map_mul _ _ _

theorem sig_div {n : ℕ} (hn : 0 < n) (a b : C[X]) : sig n (rf a / rf b) = rf (expand C n a) / rf (expand C n b) := by
  rw [II175.sigEq hn, map_div₀]
  exact congrArg₂ (· / ·) (II174.sub_emb hn a) (II174.sub_emb hn b)

/-- Interchange of the sums over rows and columns. -/
theorem swap {m : ℕ} {δ : Type} [Fintype δ] (u : Fin m → δ → C) (y : δ → C) :
    ∑ r : Fin m, Polynomial.C (∑ j, u r j * y j) * X ^ r.val =
      ∑ j, Polynomial.C (y j) * ∑ r : Fin m, Polynomial.C (u r j) * X ^ r.val := by
  simp only [map_sum, sum_mul, mul_sum, map_mul]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun r _ => by ring

/-- The equation times `E`, column by column. -/
theorem expand_sum {F κ γ : Type} [Field F] [Fintype κ] [Fintype γ] (E A B : F) (y z h s p : κ → F) (v g : γ → F) :
    E * (∑ j, y j * h j - A * ∑ j, y j * s j - B * ∑ j, z j * p j - ∑ i, v i * g i) =
      ∑ j, (y j * (E * (h j - A * s j)) - z j * (E * (B * p j))) - ∑ i, v i * (E * g i) := by
  have e1 : ∑ j, (y j * (E * (h j - A * s j)) - z j * (E * (B * p j))) =
      E * ∑ j, y j * h j - E * (A * ∑ j, y j * s j) - E * (B * ∑ j, z j * p j) := by
    simp only [mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun j _ => by ring
  have e2 : ∑ i, v i * (E * g i) = E * ∑ i, v i * g i := by
    rw [mul_sum]
    exact sum_congr rfl fun i _ => by ring
  rw [e1, e2]
  ring

variable [CharP C ℓ]

omit [CharP C ℓ] in
theorem over_X_pow (j : ℕ) : Over (ℓ := ℓ) (X ^ j : C[X]) := ⟨X ^ j, by rw [Polynomial.map_pow, map_X]⟩

omit [CharP C ℓ] in
/-- `h_j(X^q)^ℓ = h_j(X^{qℓ})`, as `h_j` is defined over `F_ℓ`. -/
theorem sig_basis_pow (hq : 0 < q) {R : C[X]} (hR : Over (ℓ := ℓ) R) (j : ℕ) :
    sig q (basisFn R j) ^ ℓ = sig (q * ℓ) (basisFn R j) := by
  have e {a : C[X]} (h : Over (ℓ := ℓ) a) : rf (expand C q a) ^ ℓ = rf (expand C (q * ℓ) a) := by
    have h1 : rf (expand C q a) ^ ℓ = rf (expand C q a ^ ℓ) := (map_pow _ _ _).symm
    rw [h1, ← map_pow, h.pow, expand_expand]
  rw [basisFn, sig_div hq, sig_div (Nat.mul_pos hq hp.out.pos), div_pow, e (over_X_pow j), e hR]

/-- The combination `∑_j a_j h_j`. -/
def combine (R : C[X]) (N : ℕ) (a : Ioc N (R.natDegree + N) → C) : RatFunc C :=
  ∑ j, rf (Polynomial.C (a j)) * basisFn R j.val

variable [Fintype (G c)]

/-- The vectors in the kernel of `M(Fr)` are the solutions, with the coefficients of the inputs. -/
theorem kernel_solution (hq : 0 < q) {R : C[X]} (hR : Over (ℓ := ℓ) R) {N m : ℕ}
    {U V : Matrix (Fin m) (Ioc N (R.natDegree + N)) (ZMod ℓ)} {W : Matrix (Fin m) (G c) (ZMod ℓ)} {E : C[X]}
    (cl : Cleared t c R N U V W E) (x : (Ioc N (R.natDegree + N)) ⊕ G c → C) :
    (∀ r, ∑ k, aeval (fr ℓ C) (pencilPoly U V W r k) (x k) = 0) ↔
      combine R N (x ∘ Sum.inl) - rf (red C (t.A c)) * sig q (combine R N (x ∘ Sum.inl)) -
          rf (red C (t.B c)) * sig q (combine R N (x ∘ Sum.inl)) ^ ℓ =
        ∑ i, rf (Polynomial.C (x (Sum.inr i))) * input t c C i := by
  have : CharP (RatFunc C) ℓ := charP_of_injective_algebraMap (algebraMap C (RatFunc C)).injective ℓ
  set A := rf (red C (t.A c)) with hA
  set B := rf (red C (t.B c)) with hB
  set f := combine R N (x ∘ Sum.inl) with hf
  let al := algebraMap (ZMod ℓ) C
  let Φ : Fin m → C := fun r => ∑ j, (al (U r j) * x (Sum.inl j) - al (V r j) * x (Sum.inl j) ^ ℓ) -
    ∑ i, al (W r i) * x (Sum.inr i)
  have row (r : Fin m) : ∑ k, aeval (fr ℓ C) (pencilPoly U V W r k) (x k) = Φ r := by
    rw [Fintype.sum_sum_type]
    have e1 (j) : aeval (fr ℓ C) (pencilPoly U V W r (Sum.inl j)) (x (Sum.inl j)) =
        al (U r j) * x (Sum.inl j) - al (V r j) * x (Sum.inl j) ^ ℓ := by
      change aeval (fr ℓ C) (Polynomial.C (U r j) - Polynomial.C (V r j) * X) _ = _
      rw [map_sub, map_mul, aeval_C, aeval_C, aeval_X, LinearMap.sub_apply, Module.End.mul_apply,
        Module.algebraMap_end_apply, Module.algebraMap_end_apply, fr_apply, Algebra.smul_def, Algebra.smul_def]
    have e2 (i) : aeval (fr ℓ C) (pencilPoly U V W r (Sum.inr i)) (x (Sum.inr i)) = -(al (W r i) * x (Sum.inr i)) := by
      change aeval (fr ℓ C) (-Polynomial.C (W r i)) _ = _
      rw [map_neg, aeval_C, LinearMap.neg_apply, Module.algebraMap_end_apply, Algebra.smul_def]
    simp only [e1, e2, sum_neg_distrib]
    exact (sub_eq_add_neg _ _).symm
  have sf : sig q f = ∑ j, rf (Polynomial.C (x (Sum.inl j))) * sig q (basisFn R j.val) := by
    rw [hf, combine, sig_sum hq]
    exact sum_congr rfl fun j _ => by rw [sig_mul hq, sig_const hq]; rfl
  have sfp : sig q f ^ ℓ = ∑ j, rf (Polynomial.C (x (Sum.inl j) ^ ℓ)) * sig (q * ℓ) (basisFn R j.val) := by
    rw [sf, sum_pow_char ℓ]
    refine sum_congr rfl fun j _ => ?_
    rw [mul_pow, sig_basis_pow hq hR, map_pow]
    exact congrArg (· * _) (map_pow _ _ _).symm
  let P : C[X] := ∑ r : Fin m, Polynomial.C (Φ r) * X ^ r.val
  have PU : P = ∑ j, (Polynomial.C (x (Sum.inl j)) * column U j - Polynomial.C (x (Sum.inl j) ^ ℓ) * column V j) -
      ∑ i, Polynomial.C (x (Sum.inr i)) * column W i := by
    have e (r : Fin m) : Φ r = ∑ j, al (U r j) * x (Sum.inl j) - ∑ j, al (V r j) * x (Sum.inl j) ^ ℓ -
        ∑ i, al (W r i) * x (Sum.inr i) := congrArg (· - _) (sum_sub_distrib _ _)
    have e' : P = ∑ r : Fin m, Polynomial.C (∑ j, al (U r j) * x (Sum.inl j)) * X ^ r.val -
        ∑ r : Fin m, Polynomial.C (∑ j, al (V r j) * x (Sum.inl j) ^ ℓ) * X ^ r.val -
          ∑ r : Fin m, Polynomial.C (∑ i, al (W r i) * x (Sum.inr i)) * X ^ r.val := by
      rw [← sum_sub_distrib, ← sum_sub_distrib]
      exact sum_congr rfl fun r _ => by rw [e, map_sub, map_sub, sub_mul, sub_mul]
    rw [e', swap (fun r j => al (U r j)), swap (fun r j => al (V r j)), swap (fun r i => al (W r i)), ← sum_sub_distrib]
    rfl
  have main : rf E * (f - A * sig q f - B * sig q f ^ ℓ - ∑ i, rf (Polynomial.C (x (Sum.inr i))) * input t c C i) =
      rf P := by
    have h1 : rf P = ∑ j, (rf (Polynomial.C (x (Sum.inl j))) * rf (column U j) -
        rf (Polynomial.C (x (Sum.inl j) ^ ℓ)) * rf (column V j)) -
          ∑ i, rf (Polynomial.C (x (Sum.inr i))) * rf (column W i) := by
      rw [PU]
      simp only [rf_eq, map_sub, map_sum, map_mul]
    have hfe : f = ∑ j, rf (Polynomial.C (x (Sum.inl j))) * basisFn R j.val := rfl
    rw [h1, sfp, sf, hfe, expand_sum]
    refine congrArg₂ (· - ·) (sum_congr rfl fun j _ => ?_) (sum_congr rfl fun i _ => ?_)
    · rw [cl.U_eq j, cl.V_eq j]
    · rw [cl.W_eq i]
  have coeffs : P = 0 ↔ ∀ r, Φ r = 0 := by
    constructor
    · intro h r
      have h1 := congrArg (fun p => p.coeff r.val) h
      simp only [P, finsetSum_coeff, coeff_C_mul_X_pow, coeff_zero] at h1
      rw [sum_eq_single r (fun r' _ hr => ite_eq_right fun e => hr (Fin.ext e.symm))
        (fun h => absurd (mem_univ r) h), ite_eq_left rfl] at h1
      exact h1
    · intro h
      exact sum_eq_zero fun r _ => by rw [h r, map_zero, zero_mul]
  simp only [row]
  rw [← coeffs]
  constructor
  · intro h
    have z : rf P = 0 := by rw [h]; exact map_zero _
    rw [← main] at z
    exact sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_left (rf_ne cl.ne))
  · intro h
    refine rf_inj ?_
    rw [← main, sub_eq_zero.mpr h, mul_zero]
    exact (map_zero _).symm

/-! ## Solutions in the finite space -/

omit [Algebra (ZMod ℓ) C] [CharP C ℓ] [Fintype (G c)] hp in
/-- A quotient `X P / R` with `R(0) ≠ 0` has no pole at zero and vanishes there. -/
theorem good_at_zero (P R : C[X]) (hR : R.eval 0 ≠ 0) :
    (rf (X * P) / rf R).denom.eval 0 ≠ 0 ∧ (rf (X * P) / rf R).num.eval 0 = 0 := by
  have R0 : R ≠ 0 := by
    rintro rfl
    exact hR eval_zero
  set f := rf (X * P) / rf R with hf
  refine ⟨fun h => hR (eval_eq_zero_of_dvd_of_eval_eq_zero (RatFunc.denom_div_dvd _ _) h), ?_⟩
  have e : f.num * R = X * P * f.denom := by
    refine rf_inj ?_
    have h1 : rf f.num / rf f.denom = rf (X * P) / rf R := num_denom f
    rw [div_eq_div_iff (rf_ne f.denom_ne_zero) (rf_ne R0)] at h1
    rw [rf_mul, h1, rf_mul (X * P)]
  have h := congrArg (eval 0) e
  rw [eval_mul, eval_mul, eval_mul, eval_X, zero_mul, zero_mul] at h
  exact (mul_eq_zero.mp h).resolve_right hR

/-- The numerator of `combine`. -/
def numerator (D N : ℕ) (a : Ioc N (D + N) → C) : C[X] := ∑ j, Polynomial.C (a j) * X ^ j.val

omit [Algebra (ZMod ℓ) C] [CharP C ℓ] [Fintype (G c)] hp in
theorem combine_eq (R : C[X]) (N : ℕ) (a : Ioc N (R.natDegree + N) → C) :
    combine R N a = rf (numerator R.natDegree N a) / rf R := by
  rw [combine, numerator, rf_sum, sum_div]
  exact sum_congr rfl fun j _ => by rw [basisFn, rf_mul, mul_div_assoc]

omit [Algebra (ZMod ℓ) C] [CharP C ℓ] [Fintype (G c)] hp in
theorem numerator_coeff (D N : ℕ) (a : Ioc N (D + N) → C) (j : Ioc N (D + N)) : (numerator D N a).coeff j.val = a j := by
  rw [numerator, finsetSum_coeff, sum_eq_single j]
  · rw [coeff_C_mul_X_pow, ite_eq_left rfl]
  · intro i _ hi
    rw [coeff_C_mul_X_pow, ite_eq_right fun e => hi (Subtype.ext e.symm)]
  · exact fun h => absurd (mem_univ j) h

omit [Algebra (ZMod ℓ) C] [CharP C ℓ] [Fintype (G c)] hp in
theorem combine_zero {R : C[X]} (R0 : R ≠ 0) {N : ℕ} {a : Ioc N (R.natDegree + N) → C} (h : combine R N a = 0) :
    a = 0 := by
  rw [combine_eq, div_eq_zero_iff] at h
  have h1 : numerator R.natDegree N a = 0 := rf_inj ((h.resolve_right (rf_ne R0)).trans (map_zero _).symm)
  funext j
  rw [← numerator_coeff R.natDegree N a j, h1, coeff_zero]
  rfl

omit [Algebra (ZMod ℓ) C] [CharP C ℓ] [Fintype (G c)] hp in
theorem combine_good {R R' : C[X]} {N : ℕ} (hR : R = X ^ N * R') (h0 : R'.eval 0 ≠ 0)
    (a : Ioc N (R.natDegree + N) → C) : (combine R N a).denom.eval 0 ≠ 0 ∧ (combine R N a).num.eval 0 = 0 := by
  have dvd : X ^ (N + 1) ∣ numerator R.natDegree N a := dvd_sum fun j _ =>
    (pow_dvd_pow X (mem_Ioc.mp j.property).1).trans (Dvd.intro_left _ rfl)
  obtain ⟨P, hP⟩ := dvd
  have e : combine R N a = rf (X * P) / rf R' := by
    have h1 : rf (X ^ N * (X * P)) / rf (X ^ N * R') = rf (X * P) / rf R' := by
      rw [rf_mul, rf_mul (X ^ N), mul_div_mul_left _ _ (rf_ne (pow_ne_zero _ X_ne_zero))]
    rw [combine_eq, hP, ← h1, ← hR, pow_succ, mul_assoc]
  rw [e]
  exact good_at_zero P R' h0

omit [Algebra (ZMod ℓ) C] [CharP C ℓ] [Fintype (G c)] hp in
/-- Contraction at zero: the equation without inputs has only the solution zero. -/
theorem contraction {ℓ : ℕ} (hq : 2 ≤ q) (hℓ : 1 ≤ ℓ) {A B : C[X]} {f : RatFunc C} (h0 : f.denom.eval 0 ≠ 0)
    (h1 : f.num.eval 0 = 0) (h : f - rf A * sig q f - rf B * sig q f ^ ℓ = 0) : f = 0 := by
  by_contra hf
  set n := f.num.comp (X ^ q) with hn
  set d := f.denom.comp (X ^ q) with hd
  obtain ⟨k, rfl⟩ : ∃ k, ℓ = k + 1 := ⟨ℓ - 1, by omega⟩
  have d0 : rf d ≠ 0 := rf_ne (comp_ne (by omega) f.denom_ne_zero)
  have f0 : rf f.denom ≠ 0 := rf_ne f.denom_ne_zero
  have e : f.num * d ^ (k + 1) = n * (f.denom * (A * d ^ k + B * n ^ k)) := by
    refine rf_inj ?_
    have h2 : rf f.num / rf f.denom - rf A * (rf n / rf d) - rf B * (rf n / rf d) ^ (k + 1) = 0 := by
      rw [num_denom]
      exact h
    simp only [rf_eq, map_mul, map_add, map_pow] at h2 d0 f0 ⊢
    rw [div_pow] at h2
    field_simp at h2
    refine mul_left_cancel₀ d0 ?_
    linear_combination h2
  obtain ⟨P, hP, nd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd f.num (RatFunc.num_ne_zero hf) 0
  generalize f.num.rootMultiplicity 0 = i at hP
  rw [map_zero, sub_zero] at hP nd
  have i0 : 1 ≤ i := by
    by_contra hi
    have : i = 0 := by omega
    rw [this, pow_zero, one_mul] at hP
    rw [hP, ← coeff_zero_eq_eval_zero] at h1
    exact nd (X_dvd_iff.mpr h1)
  have hn' : X ^ (q * i) ∣ n := by
    rw [hn, hP, mul_comp, pow_comp, X_comp, ← pow_mul]
    exact Dvd.intro _ rfl
  have cop : IsCoprime (X ^ (q * i)) (d ^ (k + 1)) := by
    refine IsCoprime.pow ((irreducible_X.coprime_iff_not_dvd).mpr fun h => h0 ?_)
    rw [X_dvd_iff, coeff_zero_eq_eval_zero, hd, eval_sig, zero_pow (by omega)] at h
    exact h
  have big : X ^ (q * i) ∣ f.num := cop.dvd_of_dvd_mul_right (e ▸ hn'.trans (Dvd.intro _ rfl))
  have le : i + 1 ≤ q * i := by nlinarith
  have : X ^ i * X ∣ X ^ i * P := by
    rw [← pow_succ, ← hP]
    exact (pow_dvd_pow X le).trans big
  exact nd ((mul_dvd_mul_iff_left (pow_ne_zero _ X_ne_zero)).mp this)

omit [CharP C ℓ] [Fintype (G c)] in
/-- The reductions have coefficients in `F_ℓ`. -/
theorem red_over (p : Polynomial ℚ) : Over (ℓ := ℓ) (red C p) := by
  refine ⟨red (ZMod ℓ) p, ?_⟩
  ext n
  rw [coeff_map, II161.redCoeff, II161.redCoeff, map_div₀, map_intCast, map_natCast]

omit hp [Algebra (ZMod ℓ) C] [CharP C ℓ] [Fintype (G c)] in
theorem input_denom_ne (i : G c) : ((1 - X ^ t.a c i) ^ t.b c i : C[X]) ≠ 0 := by
  have ha := ((t.ok c).2.2.2.2 i).2.2.1
  refine pow_ne_zero _ fun h => ?_
  have := congrArg (eval 0) h
  rw [eval_sub, eval_one, eval_pow, eval_X, zero_pow (by omega), sub_zero, eval_zero] at this
  exact one_ne_zero this

omit [CharP C ℓ] [Fintype (G c)] in
theorem input_denom_over (i : G c) : Over (ℓ := ℓ) ((1 - X ^ t.a c i) ^ t.b c i : C[X]) :=
  ⟨(1 - X ^ t.a c i) ^ t.b c i, by
    rw [Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_one, Polynomial.map_pow, map_X]⟩

omit [Fintype (G c)] in
/-- `Σ` is stable under `Fr`. -/
theorem sigma_stable (hB : red C (t.B c) ≠ 0) (s : Finset (G c)) : ∀ y ∈ sigmaR3 t c C s, y ^ ℓ ∈ sigmaR3 t c C s := by
  intro y hy
  obtain ⟨y0, hy⟩ := mem_erase.mp hy
  refine mem_erase.mpr ⟨pow_ne_zero _ y0, mem_union.mpr ((mem_union.mp hy).imp (fun h => ?_) fun h => ?_)⟩
  · obtain ⟨i, hi, h⟩ := mem_biUnion.mp h
    refine mem_biUnion.mpr ⟨i, hi, ?_⟩
    rw [Multiset.mem_toFinset, mem_roots (RatFunc.denom_ne_zero _)] at h ⊢
    exact pole_stable (red_over _) (input_denom_over t c i) (input_denom_ne t c i) h
  · rw [Multiset.mem_toFinset, mem_roots hB] at h ⊢
    exact (red_over (t.B c)).root h

/-- **The matrix criterion for (R3).** Let `N = N_pol` for all the inputs, `q^J > N`, `R = X^N ∏_{y ∈ Y} (X-y)^N`, and let
`U`, `V`, `W` be the coefficient matrices over `F_ℓ` after clearing a common denominator. Then (R3) holds exactly when
`M(Z) = [U - Z V | -W]` has full column rank at every `Z ∈ C^×`. -/
theorem R3_matrix [IsAlgClosed C] (hq : 2 ≤ q) (hqℓ : Nat.Coprime q ℓ) (hB : red C (t.B c) ≠ 0) {N J : ℕ} {R : C[X]}
    (hN : N = boundR3 t c C univ) (hJ : N < q ^ J) (hR : R = denominator (orbitSet (sigmaR3 t c C univ) q J) N)
    {m : ℕ} {U V : Matrix (Fin m) (Ioc N (R.natDegree + N)) (ZMod ℓ)} {W : Matrix (Fin m) (G c) (ZMod ℓ)} {E : C[X]}
    (cl : Cleared t c R N U V W E) :
    TestR3 t c C ↔ ∀ Z : C, Z ≠ 0 →
      (pencil U V W Z).rank = Fintype.card ((Ioc N (R.natDegree + N)) ⊕ G c) := by
  have q0 : 0 < q := by omega
  have hov : Over (ℓ := ℓ) R := hR ▸ denominator_over (sigma_stable t c hB univ) q J N
  have R0 : R ≠ 0 := hR ▸ denominator_ne _ _
  have ker := kernel_solution t c q0 hov cl
  have rank := frobenius_rank (C := C) (pencilPoly U V W)
  simp only [pencilPoly_eval] at rank
  rw [← rank]
  let R' : C[X] := ∏ y ∈ orbitSet (sigmaR3 t c C univ) q J, (X - Polynomial.C y) ^ N
  have hR' : R'.eval 0 ≠ 0 := by
    rw [eval_prod]
    refine prod_ne_zero_iff.mpr fun y hy => ?_
    obtain ⟨⟨s, i⟩, h1, rfl⟩ := mem_image.mp hy
    rw [eval_pow, eval_sub, eval_X, eval_C, zero_sub]
    exact pow_ne_zero _ (neg_ne_zero.mpr (pow_ne_zero _ (mem_erase.mp (mem_product.mp h1).1).1))
  constructor
  · intro T x hx
    have eqn := (ker x).mp hx
    have good := combine_good (R' := R') hR hR' (x ∘ Sum.inl)
    have lam0 : ∀ i, x (Sum.inr i) = 0 := by
      by_contra hne
      obtain ⟨i, hi⟩ := not_forall.mp hne
      exact T univ (fun i => x (Sum.inr i)) ⟨i, mem_univ i, hi⟩
        ⟨combine R N (x ∘ Sum.inl), good.1, good.2, eqn.trans (input_sum t c univ _).symm⟩
    have z : ∑ i, rf (Polynomial.C (x (Sum.inr i))) * input t c C i = 0 := sum_eq_zero fun i _ => by
      rw [lam0 i, map_zero]
      exact (congrArg (· * _) (map_zero _)).trans (zero_mul _)
    have f0 := contraction hq hp.out.one_lt.le good.1 good.2 (eqn.trans z)
    have a0 := combine_zero R0 f0
    funext k
    rcases k with j | i
    · exact congrFun a0 j
    · exact lam0 i
  · intro K s lam hlam
    rintro ⟨f, hf⟩
    obtain ⟨i, his, hi⟩ := hlam
    let lam' : G c → C := fun i => if i ∈ s then lam i else 0
    have hf' : SolvesR3 t c univ lam' f := by
      refine ⟨hf.1, hf.2.1, hf.2.2.trans ?_⟩
      rw [input_sum, input_sum]
      refine (sum_congr rfl fun i hi => ?_).trans (sum_subset (subset_univ s) fun i _ hi => ?_)
      · rw [show lam' i = lam i from ite_eq_left hi]
      · have : lam' i = 0 := ite_eq_right hi
        rw [this, map_zero]
        exact (congrArg (· * _) (map_zero _)).trans (zero_mul _)
    subst hN
    obtain ⟨a, ha⟩ := space_R3 t c hq hqℓ hB hf' hJ
    rw [← hR] at ha
    let x : (Ioc (boundR3 t c C univ) (R.natDegree + boundR3 t c C univ)) ⊕ G c → C :=
      Sum.elim (fun j => a j.val) lam'
    have hc : f = combine R (boundR3 t c C univ) (x ∘ Sum.inl) :=
      ha.trans (sum_coe_sort (Ioc (boundR3 t c C univ) (R.natDegree + boundR3 t c C univ))
        fun j => rf (Polynomial.C (a j)) * (rf (X ^ j) / rf R)).symm
    have hx := K x ((ker x).mpr (by
      rw [← hc]
      exact hf'.2.2.trans (input_sum t c univ lam')))
    have : lam' i = 0 := congrFun hx (Sum.inr i)
    rw [show lam' i = lam i from ite_eq_left his] at this
    exact hi this

/-! ## Existence of the matrices -/

/-- A quotient of polynomials over `F_ℓ`. -/
def Rat (x : RatFunc C) : Prop := ∃ a b : C[X], Over (ℓ := ℓ) a ∧ Over (ℓ := ℓ) b ∧ b ≠ 0 ∧ x = rf a / rf b

omit [CharP C ℓ] [Fintype (G c)] in
theorem Rat.mul {x y : RatFunc C} (hx : Rat (ℓ := ℓ) x) (hy : Rat (ℓ := ℓ) y) : Rat (ℓ := ℓ) (x * y) := by
  obtain ⟨a, b, ha, hb, b0, rfl⟩ := hx
  obtain ⟨a', b', ha', hb', b0', rfl⟩ := hy
  exact ⟨a * a', b * b', ha.mul ha', hb.mul hb', mul_ne_zero b0 b0', by rw [rf_mul, rf_mul, div_mul_div_comm]⟩

omit [CharP C ℓ] [Fintype (G c)] in
theorem Rat.sub {x y : RatFunc C} (hx : Rat (ℓ := ℓ) x) (hy : Rat (ℓ := ℓ) y) : Rat (ℓ := ℓ) (x - y) := by
  obtain ⟨a, b, ha, hb, b0, rfl⟩ := hx
  obtain ⟨a', b', ha', hb', b0', rfl⟩ := hy
  refine ⟨a * b' - b * a', b * b', ?_, hb.mul hb', mul_ne_zero b0 b0', ?_⟩
  · obtain ⟨u, hu⟩ := ha.mul hb'
    obtain ⟨v, hv⟩ := hb.mul ha'
    exact ⟨u - v, by rw [hu, hv, Polynomial.map_sub]⟩
  · rw [div_sub_div _ _ (rf_ne b0) (rf_ne b0')]
    simp only [rf_eq, map_sub, map_mul]

omit [CharP C ℓ] [Fintype (G c)] in
theorem Rat.sig {x : RatFunc C} (hx : Rat (ℓ := ℓ) x) {n : ℕ} (hn : 0 < n) : Rat (ℓ := ℓ) (sig n x) := by
  obtain ⟨a, b, ⟨a₀, rfl⟩, ⟨b₀, rfl⟩, b0, rfl⟩ := hx
  exact ⟨_, _, ⟨expand _ n a₀, (map_expand).symm⟩, ⟨expand _ n b₀, (map_expand).symm⟩, (expand_ne_zero hn).mpr b0,
    sig_div hn _ _⟩

omit [CharP C ℓ] [Fintype (G c)] in
theorem Rat.poly {a : C[X]} (ha : Over (ℓ := ℓ) a) : Rat (ℓ := ℓ) (rf a) :=
  ⟨a, 1, ha, ⟨1, (Polynomial.map_one _).symm⟩, one_ne_zero, by
    have : rf (1 : C[X]) = 1 := map_one _
    rw [this, div_one]⟩

omit [CharP C ℓ] [Fintype (G c)] in
/-- A common denominator for a finite family. -/
theorem clear_family {κ : Type} [Fintype κ] (x : κ → RatFunc C) (h : ∀ k, Rat (ℓ := ℓ) (x k)) :
    ∃ (E : C[X]) (m : ℕ) (M : Matrix (Fin m) κ (ZMod ℓ)), E ≠ 0 ∧ ∀ k, rf E * x k = rf (column M k) := by
  choose a b ha hb b0 hx using h
  have prod (s : Finset κ) : Over (ℓ := ℓ) (∏ k ∈ s, b k) := by
    induction s using Finset.induction_on with
    | empty => exact ⟨1, (Polynomial.map_one _).symm⟩
    | insert k s hk ih =>
      rw [prod_insert hk]
      exact (hb k).mul ih
  choose p hp' using fun k => (ha k).mul (prod (univ.erase k))
  let m := univ.sup (fun k => (p k).natDegree) + 1
  refine ⟨∏ k, b k, m, Matrix.of fun r k => (p k).coeff r.val, prod_ne_zero_iff.mpr fun k _ => b0 k, fun k => ?_⟩
  have e1 : rf (∏ k, b k) * x k = rf (a k * ∏ i ∈ univ.erase k, b i) := by
    rw [← mul_prod_erase univ b (mem_univ k), hx k, rf_mul, rf_mul]
    field_simp [rf_ne (b0 k)]
  have deg : ((p k).map (algebraMap (ZMod ℓ) C)).natDegree < m :=
    (natDegree_map_le).trans_lt (Nat.lt_succ_of_le (le_sup (f := fun k => (p k).natDegree) (mem_univ k)))
  rw [e1, hp' k]
  refine congrArg rf ?_
  conv_lhs => rw [as_sum_range_C_mul_X_pow' _ deg, sum_range]
  exact sum_congr rfl fun r _ => by rw [coeff_map]; rfl

omit [CharP C ℓ] in
/-- **The coefficient matrices of (R3) exist**, for every `R ≠ 0` with coefficients in `F_ℓ`. -/
theorem cleared_exists (hq : 0 < q) {R : C[X]} (hR : Over (ℓ := ℓ) R) (R0 : R ≠ 0) (N : ℕ) :
    ∃ (m : ℕ) (U V : Matrix (Fin m) (Ioc N (R.natDegree + N)) (ZMod ℓ)) (W : Matrix (Fin m) (G c) (ZMod ℓ)) (E : C[X]),
      Cleared t c R N U V W E := by
  have hj (j : ℕ) : Rat (ℓ := ℓ) (basisFn R j) := ⟨X ^ j, R, over_X_pow j, hR, R0, rfl⟩
  let x : (Ioc N (R.natDegree + N)) ⊕ ((Ioc N (R.natDegree + N)) ⊕ G c) → RatFunc C :=
    Sum.elim (fun j => basisFn R j.val - rf (red C (t.A c)) * sig q (basisFn R j.val))
      (Sum.elim (fun j => rf (red C (t.B c)) * sig (q * ℓ) (basisFn R j.val)) (input t c C))
  obtain ⟨E, m, M, E0, hM⟩ := clear_family (ℓ := ℓ) x fun k => by
    rcases k with j | j | i
    · exact (hj j).sub ((Rat.poly (red_over _)).mul ((hj j).sig hq))
    · exact (Rat.poly (red_over _)).mul ((hj j).sig (Nat.mul_pos hq hp.out.pos))
    · exact ⟨_, _, red_over _, input_denom_over t c i, input_denom_ne t c i, rfl⟩
  exact ⟨m, Matrix.of fun r j => M r (Sum.inl j), Matrix.of fun r j => M r (Sum.inr (Sum.inl j)),
    Matrix.of fun r i => M r (Sum.inr (Sum.inr i)), E, E0, fun j => hM (Sum.inl j), fun j => hM (Sum.inr (Sum.inl j)),
    fun i => hM (Sum.inr (Sum.inr i))⟩

end R3

end CandidateII.Local.Residual
