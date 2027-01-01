import ArticleOne.I4DescensoOperatorRotation
import ArticleOne.I4DescensoPlaceSpecialization

/-!
# Transport of the independence of values along a continuous homomorphism and a rotation

`Specialization.IndependenceFor σ α I` says that, at the image `σ α` of `α`, linear independence of the
classes modulo rational functions gives algebraic independence of the values over `σ(K)`, for every list of
operator series indexed by `I`. This file moves that statement from one image of `α` to another one.

* `exists_relabel`: two embeddings of `K` in the same field have the same image, the algebraic closure of
  the prime field, so they differ by an automorphism of `K`.
* `transport`: if `φ β = φ ζ * ψ (σ α)` with `ψ` a continuous ring homomorphism between complete normed
  fields and `ζ` a root of unity, the statement at `σ α` implies the statement at `φ β`.
* `descend`: the statement at the image under a continuous homomorphism implies the statement at the point.

This is the second part of the proof of Corollary 17.3 of Article I, for arbitrary complete normed fields.
The library proves the case of the complex numbers (`I4Descenso.Rotation.transport`).
-/

set_option autoImplicit false
open ArticleI I4Descenso I4Descenso.Specialization
open scoped Classical

namespace CandidateI.Orbits.Transport
noncomputable section

instance closed : IsAlgClosed K :=
  (IsAlgClosed.algebraicClosure_eq_bot_iff K ℂ).mp (algebraicClosure.algebraicClosure_eq_bot ℚ ℂ)

/-- The image of one embedding of `K` contains the image of any other. -/
theorem mem_range_of_embedding {E : Type*} [Field E] (σ φ : K →+* E) (x : K) : φ x ∈ σ.range := by
  let P := minpoly ℚ x
  have nz : P.map (algebraMap ℚ K) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (algebraMap ℚ K).injective).mpr
      (minpoly.ne_zero (Algebra.IsIntegral.isIntegral (R := ℚ) x))
  have root : ((P.map (algebraMap ℚ K)).map σ).IsRoot (φ x) := by
    rw [Polynomial.IsRoot, Polynomial.map_map,
      Subsingleton.elim (σ.comp (algebraMap ℚ K)) (φ.comp (algebraMap ℚ K)), ← Polynomial.map_map,
      Polynomial.eval_map_apply, Polynomial.eval_map_algebraMap, minpoly.aeval, map_zero]
  exact (IsAlgClosed.splits (P.map (algebraMap ℚ K))).mem_range_of_isRoot nz root

/-- Two embeddings of `K` in a field differ by an automorphism of `K`. -/
theorem exists_relabel {E : Type*} [Field E] (σ φ : K →+* E) :
    ∃ τ : K ≃+* K, σ.comp τ.toRingHom = φ := by
  let a : K →+* σ.range := σ.rangeRestrict
  let b : K →+* σ.range := φ.codRestrict σ.range (mem_range_of_embedding σ φ)
  have ha : Function.Bijective a := ⟨fun x y h => σ.injective (congrArg Subtype.val h),
    σ.rangeRestrict_surjective⟩
  have hb : Function.Bijective b := by
    refine ⟨fun x y h => φ.injective (congrArg Subtype.val h), ?_⟩
    rintro ⟨_, ⟨x, rfl⟩⟩
    obtain ⟨y, hy⟩ := mem_range_of_embedding φ σ x
    exact ⟨y, Subtype.ext hy⟩
  refine ⟨(RingEquiv.ofBijective b hb).trans (RingEquiv.ofBijective a ha).symm, RingHom.ext fun x => ?_⟩
  exact congrArg Subtype.val ((RingEquiv.ofBijective a ha).apply_symm_apply (b x))

/-- Every root of unity of a field that receives `K` is the image of a root of unity of `K`. -/
theorem exists_root {E : Type*} [Field E] (σ : K →+* E) {e : ℕ} (ep : 0 < e) {ζ : E} (root : ζ ^ e = 1) :
    ∃ a : K, a ^ e = 1 ∧ σ a = ζ := by
  have nz : (Polynomial.X ^ e - Polynomial.C 1 : Polynomial K) ≠ 0 := Polynomial.X_pow_sub_C_ne_zero ep 1
  have isRoot : ((Polynomial.X ^ e - Polynomial.C 1 : Polynomial K).map σ).IsRoot ζ := by
    simp [root]
  obtain ⟨a, ha⟩ := (IsAlgClosed.splits (Polynomial.X ^ e - Polynomial.C 1 : Polynomial K)).mem_range_of_isRoot
    nz isRoot
  exact ⟨a, σ.injective (by rw [map_pow, ha, root, map_one]), ha⟩

/-- `IndependentAt` in terms of evaluation of polynomials. -/
theorem independentAt_iff {E : Type*} [NormedField E] {I : Type*} (σ : K →+* E) (y : I → E) :
    IndependentAt σ y ↔ ∀ P : MvPolynomial I K, MvPolynomial.eval₂ σ y P = 0 → P = 0 := by
  let _ := σ.toAlgebra
  change AlgebraicIndependent K y ↔ _
  rw [algebraicIndependent_iff]
  rfl

/-- Independence of classes for the two copies of the quotient by rational functions. -/
theorem independent_iff {I : Type*} (f : I → Series) :
    LinearIndependent K (fun i => cl (f i)) ↔ LinearIndependent K (fun i => Rotation.cl (f i)) := by
  have key (c : I →₀ K) : Finsupp.linearCombination K (fun i => cl (f i)) c = 0 ↔
      Finsupp.linearCombination K (fun i => Rotation.cl (f i)) c = 0 := by
    have h1 : Finsupp.linearCombination K (fun i => cl (f i)) c =
        cl (Finsupp.linearCombination K f c) := by
      simp only [Finsupp.linearCombination_apply, map_finsuppSum, map_smul]
    have h2 : Finsupp.linearCombination K (fun i => Rotation.cl (f i)) c =
        Rotation.cl (Finsupp.linearCombination K f c) := by
      simp only [Finsupp.linearCombination_apply, map_finsuppSum, map_smul]
    have e1 : cl (Finsupp.linearCombination K f c) = 0 ↔
        Finsupp.linearCombination K f c ∈ rational := Submodule.Quotient.mk_eq_zero _
    have e2 : Rotation.cl (Finsupp.linearCombination K f c) = 0 ↔
        Finsupp.linearCombination K f c ∈ Rotation.rational K := Submodule.Quotient.mk_eq_zero _
    rw [h1, h2, e1, e2, rational_eq_article]
  rw [linearIndependent_iff, linearIndependent_iff]
  exact forall_congr' fun c => imp_congr_left (key c)

variable {E E' : Type*} [NormedField E] [CompleteSpace E] [NormedField E']

/-- **Transport.** If `φ β = φ ζ * ψ (σ α)` with `ψ` continuous and `ζ` a root of unity, the independence of
values at `σ α` implies the independence of values at `φ β`. -/
theorem transport {α β ζ : K} {e : ℕ} (ep : 0 < e) (root : ζ ^ e = 1) (σ : K →+* E) (φ : K →+* E')
    (ψ : E →+* E') (cont : Continuous ψ) (arg : φ β = φ ζ * ψ (σ α)) (lt : ‖σ α‖ < 1) {I : Type}
    (h : IndependenceFor σ α I) : IndependenceFor φ β I := by
  intro f mem li
  obtain ⟨τ, hτ⟩ := exists_relabel (ψ.comp σ) φ
  have nz : ζ ≠ 0 := fun z => by
    rw [z, zero_pow ep.ne'] at root
    exact zero_ne_one root
  let G : I → Series := fun i => PowerSeries.map τ.toRingHom (PowerSeries.rescale ζ (f i))
  have Gmem (i : I) : G i ∈ operatorSeries :=
    mapOperatorSeries τ (operatorSeries_rescale (mem i) e ep root)
  have Gli : LinearIndependent K (fun i => cl (G i)) :=
    (independent_iff G).mpr (Rotation.mapIndependent τ _
      (Rotation.rescaleIndependent ζ nz _ ((independent_iff f).mp li)))
  have vals (i : I) : ψ (value σ (G i) (σ α)) = value φ (f i) (φ β) := by
    have s : Summable (term σ (G i) (σ α)) := (operatorConverges σ (Gmem i) _ lt).of_norm
    have t := s.hasSum.map ψ cont
    refine Eq.trans t.tsum_eq.symm (tsum_congr fun n => ?_)
    have hc : ψ (σ (τ (ζ ^ n * PowerSeries.coeff n (f i)))) = φ (ζ ^ n * PowerSeries.coeff n (f i)) :=
      DFunLike.congr_fun hτ _
    change ψ (σ (PowerSeries.coeff n (G i)) * (σ α) ^ n) = φ (PowerSeries.coeff n (f i)) * (φ β) ^ n
    rw [PowerSeries.coeff_map, PowerSeries.coeff_rescale, map_mul]
    change ψ (σ (τ (ζ ^ n * PowerSeries.coeff n (f i)))) * _ = _
    rw [hc, arg, map_mul, map_pow, map_pow, mul_pow]
    ring
  have ind := (independentAt_iff _ _).mp (h G Gmem Gli)
  refine (independentAt_iff _ _).mpr fun P hP => ?_
  apply MvPolynomial.map_injective τ.toRingHom τ.injective
  rw [map_zero]
  apply ind
  apply ψ.injective
  rw [map_zero, ← hP, MvPolynomial.eval₂_map, MvPolynomial.hom_eval₂, ← RingHom.comp_assoc, hτ]
  exact congrArg (fun y => MvPolynomial.eval₂ φ y P) (funext vals)

/-- The independence of values at the image of a point under a continuous homomorphism implies the
independence at the point. -/
theorem descend {α : K} (σ : K →+* E) (ι : E →+* E') (cont : Continuous ι) (lt : ‖σ α‖ < 1) {I : Type}
    (h : IndependenceFor (ι.comp σ) α I) : IndependenceFor σ α I := by
  intro f mem li
  have vals (i : I) : ι (value σ (f i) (σ α)) = value (ι.comp σ) (f i) (ι.comp σ α) := by
    have s : Summable (term σ (f i) (σ α)) := (operatorConverges σ (mem i) _ lt).of_norm
    refine Eq.trans (s.hasSum.map ι cont).tsum_eq.symm (tsum_congr fun n => ?_)
    change ι (σ (PowerSeries.coeff n (f i)) * (σ α) ^ n) = _
    rw [map_mul, map_pow]
    rfl
  have ind := (independentAt_iff _ _).mp (h f mem li)
  refine (independentAt_iff _ _).mpr fun P hP => ind P ?_
  rw [← funext vals]
  exact (MvPolynomial.eval₂_comp_left ι σ (fun i => value σ (f i) (σ α)) P).symm.trans (by rw [hP, map_zero])

end
end CandidateI.Orbits.Transport
