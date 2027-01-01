import ArticleOne.I4BaseLiftCleared
import ArticleOne.I4BaseLink
import ArticleOne.BAffine
import Mathlib.RingTheory.LaurentSeries

/-!
# Rank preservation and lifting (Article I, Proposition 17.1, label `equivCL`)

For one list `f_1, …, f_t` in `𝓕` and one point `α` with `0 < |α| < 1`: the equality of Conjecture C
holds if and only if every relation among the values `f_i(α)` is the specialization of a relation
over `K(z)` among the `f_i` and finitely many dilates `V_n f_i`.

`IsLift F α Q P` says that `Q` is such a relation over `K(z)` among the series `F` and that `P` is its
specialization at `α`. `PolyLift` is the same with coefficients in `K[z]`; the two are equivalent by
clearing denominators (`isLift_of_poly`, `poly_of_isLift`).

* (1) ⇒ (2), without dilates: the presentation `f = M g + r` by a basis of classes and the lift
  `P(Y + r(α) - r(z))` of the stable project (`Disc.Presentation.lift`, `Disc.clearLift`).
* (2) ⇒ (1): the functional independence of a basis of classes of the enlarged list turns the relation
  over `K(z)` into an identity (`subst_zero`), whose specialization at `α` is an identity for `P`
  after an affine substitution. On the coordinates of `g` the substitution has independent rows.
-/

set_option autoImplicit false

noncomputable section
namespace CandidateI.EquivCL
open ArticleI MvPolynomial I4Base
open scoped Classical RatFunc

/-- `Q ∈ K(z)[(Y_j)_{j ∈ τ}]` has coefficients without pole at `α`, vanishes at the series `F_j`
(in `K((z))`), and `Q(α, Y) = P(Y)`. -/
def IsLift {τ : Type} (F : τ → Series) (α : K) (Q : MvPolynomial τ (RatFunc K))
    (P : MvPolynomial τ K) : Prop :=
  (∀ m, (Q.coeff m).denom.eval α ≠ 0) ∧
  eval₂ (algebraMap (RatFunc K) (LaurentSeries K)) (fun j => HahnSeries.ofPowerSeries ℤ K (F j)) Q = 0 ∧
  ∀ m, (Q.coeff m).eval (RingHom.id K) α = P.coeff m

/-- The same with coefficients in `K[z]`. -/
def PolyLift {τ : Type} (F : τ → Series) (α : K) (P : MvPolynomial τ K) : Prop :=
  ∃ Q : MvPolynomial τ (Polynomial K),
    MvPolynomial.map (Polynomial.evalRingHom α) Q = P ∧ functionEval F Q = 0

/-! ### Clearing denominators -/

section Clear
variable {τ : Type} {F : τ → Series} {α : K}

theorem laurent_eval (F : τ → Series) (Q : MvPolynomial τ (Polynomial K)) :
    eval₂ (algebraMap (RatFunc K) (LaurentSeries K)) (fun j => HahnSeries.ofPowerSeries ℤ K (F j))
      (MvPolynomial.map (algebraMap (Polynomial K) (RatFunc K)) Q) =
        HahnSeries.ofPowerSeries ℤ K (functionEval F Q) := by
  rw [eval₂_map]
  have E : eval₂Hom ((algebraMap (RatFunc K) (LaurentSeries K)).comp
      (algebraMap (Polynomial K) (RatFunc K))) (fun j => HahnSeries.ofPowerSeries ℤ K (F j)) =
        (HahnSeries.ofPowerSeries ℤ K).comp (functionEval F) := by
    apply MvPolynomial.ringHom_ext
    · intro p
      rw [eval₂Hom_C,RingHom.comp_apply,RingHom.comp_apply,functionEval,eval₂Hom_C]
      change _ = HahnSeries.ofPowerSeries ℤ K (polyCoeff p)
      rw [polyCoeff_coe]
      exact (RatFunc.coe_coe p).symm
    · intro j
      rw [eval₂Hom_X',RingHom.comp_apply,functionEval,eval₂Hom_X']
  exact DFunLike.congr_fun E Q

theorem isLift_of_poly {P : MvPolynomial τ K} {Q : MvPolynomial τ (Polynomial K)}
    (h : MvPolynomial.map (Polynomial.evalRingHom α) Q = P) (z : functionEval F Q = 0) :
    IsLift F α (MvPolynomial.map (algebraMap (Polynomial K) (RatFunc K)) Q) P := by
  refine ⟨fun m => ?_,?_,fun m => ?_⟩
  · rw [coeff_map,RatFunc.denom_algebraMap,Polynomial.eval_one]
    exact one_ne_zero
  · rw [laurent_eval,z,map_zero]
  · rw [coeff_map,← h,coeff_map,RatFunc.eval_algebraMap,Algebra.algebraMap_self,RingHom.id_apply,
      Polynomial.eval₂_id,Polynomial.coe_evalRingHom]

local notation "ρ" => algebraMap (Polynomial K) (RatFunc K)

theorem poly_of_isLift {Q : MvPolynomial τ (RatFunc K)} {P : MvPolynomial τ K}
    (h : IsLift F α Q P) : PolyLift F α P := by
  obtain ⟨den,van,spec⟩ := h
  let d := fun m => (Q.coeff m).denom
  let D := ∏ m ∈ Q.support, d m
  have hD : D.eval α ≠ 0 := by
    rw [Polynomial.eval_prod]
    exact Finset.prod_ne_zero_iff.mpr fun m _ => den m
  have dvd (m) : ∃ q, m ∈ Q.support → D = d m * q := by
    by_cases hm : m ∈ Q.support
    · obtain ⟨q,hq⟩ := Finset.dvd_prod_of_mem d hm
      exact ⟨q,fun _ => hq⟩
    · exact ⟨0,fun h => absurd h hm⟩
  choose q hq using dvd
  let N := fun m => (Q.coeff m).num * q m
  have key (m) (hm : m ∈ Q.support) : ρ (N m) = ρ D * Q.coeff m := by
    have nz : ρ (d m) ≠ 0 := RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero _)
    have e : ρ (Q.coeff m).num = Q.coeff m * ρ (d m) :=
      (div_eq_iff nz).mp (RatFunc.num_div_denom (Q.coeff m))
    rw [hq m hm]
    simp only [N,map_mul,e]
    ring
  let c : Polynomial K := Polynomial.C (D.eval α)⁻¹
  let Q₁ : MvPolynomial τ (Polynomial K) := C c * ∑ m ∈ Q.support, monomial m (N m)
  have im : MvPolynomial.map ρ Q₁ = C (ρ (c * D)) * Q := by
    have s : MvPolynomial.map ρ (∑ m ∈ Q.support, monomial m (N m)) = C (ρ D) * Q := by
      calc
        _ = ∑ m ∈ Q.support, C (ρ D) * monomial m (Q.coeff m) := by
          rw [map_sum]
          exact Finset.sum_congr rfl fun m hm => by rw [map_monomial,key m hm,C_mul_monomial]
        _ = _ := by rw [← Finset.mul_sum,← Q.as_sum]
    change MvPolynomial.map ρ (C c * ∑ m ∈ Q.support, monomial m (N m)) = _
    rw [map_mul,map_C,s,← mul_assoc,← map_mul C,← map_mul ρ]
  have hc : Polynomial.eval α (c * D) = 1 := by
    rw [Polynomial.eval_mul]
    change Polynomial.eval α (Polynomial.C (D.eval α)⁻¹) * _ = 1
    rw [Polynomial.eval_C,inv_mul_cancel₀ hD]
  refine ⟨Q₁,?_,?_⟩
  · ext m : 1
    have e : ρ (Q₁.coeff m) = ρ (c * D) * Q.coeff m := by
      have u : (MvPolynomial.map ρ Q₁).coeff m = ρ (Q₁.coeff m) := coeff_map _ _ _
      have w : (C (ρ (c * D)) * Q).coeff m = ρ (c * D) * Q.coeff m := coeff_C_mul _ _ _
      rw [← u,im,w]
    have v : RatFunc.eval (RingHom.id K) α (ρ (Q₁.coeff m)) =
        RatFunc.eval (RingHom.id K) α (ρ (c * D)) *
          RatFunc.eval (RingHom.id K) α (Q.coeff m) := by
      rw [e,RatFunc.eval_mul]
      · rw [RatFunc.denom_algebraMap,Polynomial.eval₂_one]
        exact one_ne_zero
      · rw [Polynomial.eval₂_id]
        exact den m
    rw [RatFunc.eval_algebraMap,RatFunc.eval_algebraMap,Algebra.algebraMap_self,RingHom.id_apply,
      RingHom.id_apply,Polynomial.eval₂_id,Polynomial.eval₂_id,hc,one_mul,spec m] at v
    rw [coeff_map]
    exact v
  · apply HahnSeries.ofPowerSeries_injective (Γ := ℤ)
    rw [map_zero,← laurent_eval,im,eval₂_mul,van,mul_zero]

end Clear

/-! ### From rank preservation to lifting -/

section Rank
variable {I : Type} [Fintype I] {f : I → Series} {α : K} {y : I → ℂ}

/-- The equality of Conjecture C makes the values of a basis of classes independent. -/
theorem independent_of_rank (v : Values f α y) {J : Type} [Fintype J] (a : J → I)
    (span : Submodule.span K (Set.range ((cl ∘ f) ∘ a)) = Submodule.span K (Set.range (cl ∘ f)))
    (li : LinearIndependent K ((cl ∘ f) ∘ a))
    (r : Algebra.trdeg K (IntermediateField.adjoin K (Set.range y)) = (classRank f : Cardinal)) :
    AlgebraicIndependent K (y ∘ a) := by
  rw [fieldReduction v a span] at r
  have card : classRank f = Fintype.card J := by rw [classRank,← span,finrank_span_eq_card li]
  let t : J → IntermediateField.adjoin K (Set.range (y ∘ a)) := fun j =>
    ⟨(y ∘ a) j,IntermediateField.subset_adjoin K _ ⟨j,rfl⟩⟩
  have alg : Algebra.IsAlgebraic (Algebra.adjoin K (Set.range t))
      (IntermediateField.adjoin K (Set.range (y ∘ a))) := by
    constructor
    rintro ⟨x,hx⟩
    induction hx using IntermediateField.adjoin_induction with
    | mem x h =>
      obtain ⟨j,rfl⟩ := h
      exact isAlgebraic_algebraMap
        (⟨t j,Algebra.subset_adjoin ⟨j,rfl⟩⟩ : Algebra.adjoin K (Set.range t))
    | algebraMap x =>
      exact isAlgebraic_algebraMap (algebraMap K (Algebra.adjoin K (Set.range t)) x)
    | add x y hx hy p q => exact p.add q
    | inv x hx p => exact p.inv
    | mul x y hx hy p q => exact p.mul q
  have : FaithfulSMul K (IntermediateField.adjoin K (Set.range (y ∘ a))) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (RingHom.injective _)
  have base := Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite K t
    (by rw [r,card,Cardinal.mk_fintype])
  exact base.1.map' (f := (IntermediateField.adjoin K (Set.range (y ∘ a))).val)
    Subtype.val_injective

theorem lift_of_independent {J : Type} [Fintype J] (B : Disc.Presentation embed rational f J)
    (ha : InDisc α)
    (ind : AlgebraicIndependent K (fun j => Disc.value embed (f (B.a j)) (embed α)))
    (P : MvPolynomial I K)
    (rel : eval₂Hom embed (fun i => Disc.value embed (f i) (embed α)) P = 0) :
    PolyLift f α P := by
  by_cases nz : P = 0
  · exact ⟨0,by rw [map_zero,nz],map_zero _⟩
  have ind' : letI : Algebra K ℂ := embed.toAlgebra
      AlgebraicIndependent K (fun j => Disc.value embed (f (B.a j)) (embed α)) := by
    change @AlgebraicIndependent J K ℂ _ _ _ (algebraMap K ℂ).toAlgebra
    rw [toAlgebra_algebraMap]
    exact ind
  obtain ⟨_,_,_,zero⟩ := Disc.Presentation.lift embed B α ha.2 ind' P rel
  obtain ⟨D,n,clear⟩ := Disc.commonDenominator embed B.r
  obtain ⟨image,spec,_⟩ := Disc.clearLift embed B.r D n clear α ha.2 P nz
  refine ⟨_,spec,?_⟩
  have ψ : (Disc.series embed).toRingHom.comp (algebraMap (Polynomial K) (Disc.Regular embed)) =
      polyCoeff.toRingHom :=
    RingHom.ext fun p => (Disc.series_poly embed p).trans (polyCoeff_coe p).symm
  have vanish := congrArg (eval₂Hom (Disc.series embed).toRingHom f) image
  rw [eval₂Hom_map_hom,ψ,map_mul,zero,mul_zero] at vanish
  exact vanish

end Rank

/-! ### From lifting to rank preservation -/

/-- Series independent over `K[z]` are independent over the rational functions regular on the disc. -/
theorem regular_independent {J : Type} {g : J → Series} (inj : Function.Injective (functionEval g))
    (P : MvPolynomial J (Disc.Regular embed))
    (h : eval₂Hom (Disc.series embed).toRingHom g P = 0) : P = 0 := by
  have clear : ∃ (d : Disc.denominators embed) (P₁ : MvPolynomial J (Polynomial K)),
      MvPolynomial.map (algebraMap (Polynomial K) (Disc.Regular embed)) P₁ =
        C (algebraMap (Polynomial K) (Disc.Regular embed) (d : Polynomial K)) * P := by
    clear h
    induction P using MvPolynomial.induction_on with
    | C a =>
      obtain ⟨⟨n,d⟩,e⟩ := IsLocalization.surj (Disc.denominators embed) a
      refine ⟨d,C n,?_⟩
      rw [map_C,← map_mul C,mul_comm _ a]
      exact congrArg C e.symm
    | add p q hp hq =>
      obtain ⟨d,p₁,hp⟩ := hp
      obtain ⟨e,q₁,hq⟩ := hq
      refine ⟨d*e,C (e : Polynomial K) * p₁ + C (d : Polynomial K) * q₁,?_⟩
      rw [map_add,map_mul,map_mul,map_C,map_C,hp,hq,Submonoid.coe_mul,map_mul,map_mul C]
      ring
    | mul_X p i hp =>
      obtain ⟨d,p₁,hp⟩ := hp
      exact ⟨d,p₁ * X i,by rw [map_mul,hp,map_X,mul_assoc]⟩
  obtain ⟨d,P₁,e⟩ := clear
  have ψ : (Disc.series embed).toRingHom.comp (algebraMap (Polynomial K) (Disc.Regular embed)) =
      polyCoeff.toRingHom :=
    RingHom.ext fun p => (Disc.series_poly embed p).trans (polyCoeff_coe p).symm
  have v := congrArg (eval₂Hom (Disc.series embed).toRingHom g) e
  rw [eval₂Hom_map_hom,ψ,map_mul,h,mul_zero] at v
  have z : P₁ = 0 := inj (v.trans (map_zero _).symm)
  rw [z,map_zero] at e
  refine (mul_eq_zero.mp e.symm).resolve_left fun c => ?_
  have c' := C_injective J (Disc.Regular embed) (c.trans C_0.symm)
  exact nonZeroDivisors.ne_zero (Disc.denom_le embed d.2)
    (IsLocalization.injective (Disc.Regular embed) (Disc.denom_le embed) (c'.trans (map_zero _).symm))

/-- A relation over `K(z)` among solutions, specialized at `α`, vanishes identically after the affine
substitution that expresses the list by a basis of its classes. -/
theorem subst_zero {τ : Type} {S : Alphabet} (hs : PrimeSet S) {F : τ → Series}
    (sol : ∀ k, SolutionOn S (F k)) {J : Type} [Fintype J]
    (B : Disc.Presentation embed rational F J) {α : K} (ha : InDisc α) {P : MvPolynomial τ K}
    (h : PolyLift F α P) :
    bind₁ (I6B.affine B.M (fun k => Disc.point embed α ha.2 (B.r k))) P = 0 := by
  obtain ⟨Q,hP,van⟩ := h
  let ι := algebraMap (Polynomial K) (Disc.Regular embed)
  let L : τ → MvPolynomial J (Disc.Regular embed) := fun k =>
    C (B.r k) + ∑ j, C (algebraMap K (Disc.Regular embed) (B.M k j)) * X j
  have hF (k : τ) : eval₂Hom (Disc.series embed).toRingHom (F ∘ B.a) (L k) = F k := by
    have cst (c : K) : (Disc.series embed).toRingHom (algebraMap K (Disc.Regular embed) c) =
        algebraMap K Series c := (Disc.series embed).commutes c
    conv_rhs => rw [B.formal k]
    simp only [L,map_add,map_sum,map_mul,eval₂Hom_C,eval₂Hom_X',cst,Function.comp_apply]
    exact add_comm _ _
  have zero : eval₂Hom (C.comp ι) L Q = 0 := by
    apply regular_independent
      (PrintedFace.functionEval_injective hs (fun j => sol (B.a j)) B.independent)
    have E : (eval₂Hom (Disc.series embed).toRingHom (F ∘ B.a)).comp (eval₂Hom (C.comp ι) L) =
        functionEval F := by
      apply MvPolynomial.ringHom_ext
      · intro p
        rw [RingHom.comp_apply,eval₂Hom_C,functionEval,eval₂Hom_C]
        change eval₂Hom (Disc.series embed).toRingHom (F ∘ B.a) (C (ι p)) = polyCoeff p
        rw [eval₂Hom_C]
        exact (Disc.series_poly embed p).trans (polyCoeff_coe p).symm
      · intro k
        rw [RingHom.comp_apply,eval₂Hom_X',functionEval,eval₂Hom_X']
        exact hF k
    exact (DFunLike.congr_fun E Q).trans van
  let π := (Disc.point embed α ha.2).toRingHom
  have E : (MvPolynomial.map π).comp (eval₂Hom (C.comp ι) L) =
      (bind₁ (I6B.affine B.M (fun k => Disc.point embed α ha.2 (B.r k)))).toRingHom.comp
        (MvPolynomial.map (Polynomial.evalRingHom α)) := by
    apply MvPolynomial.ringHom_ext
    · intro p
      rw [RingHom.comp_apply,RingHom.comp_apply,eval₂Hom_C,map_C]
      change MvPolynomial.map π (C (ι p)) = bind₁ _ (C (p.eval α))
      rw [map_C,bind₁_C_right]
      exact congrArg C (Disc.point_poly embed α ha.2 p)
    · intro k
      rw [RingHom.comp_apply,RingHom.comp_apply,eval₂Hom_X',map_X]
      change MvPolynomial.map π (L k) = bind₁ _ (X k)
      rw [bind₁_X_right]
      have cst (c : K) : π (algebraMap K (Disc.Regular embed) c) = c := (Disc.point embed α ha.2).commutes c
      simp only [L,I6B.affine,map_add,map_sum,map_mul,map_C,map_X,cst]
      rfl
  rw [← hP]
  exact (DFunLike.congr_fun E Q).symm.trans
    ((congrArg (MvPolynomial.map π) zero).trans (map_zero _))

/-- Lifting after adjoining dilates makes the values of a basis of classes independent. -/
theorem independent_of_lifts {I : Type} [Fintype I] {f : I → Series}
    (hf : ∀ i, ∃ S, SolutionOn S (f i)) {α : K} (ha : InDisc α) {J : Type} [Fintype J] (a : J → I)
    (li : LinearIndependent K ((cl ∘ f) ∘ a)) (y : I → ℂ)
    (lift : ∀ P : MvPolynomial I K, aeval y P = 0 →
      ∃ (s : ℕ) (n : Fin s → ℕ) (i : Fin s → I), (∀ j, 1 ≤ n j) ∧
        PolyLift (Sum.elim f fun j => V (n j) (f (i j))) α (rename Sum.inl P)) :
    AlgebraicIndependent K (y ∘ a) := by
  rw [algebraicIndependent_iff]
  intro P₀ h₀
  obtain ⟨s,n,i,pos,lifted⟩ := lift (rename a P₀) (by rw [aeval_rename]; exact h₀)
  let F : I ⊕ Fin s → Series := Sum.elim f fun j => V (n j) (f (i j))
  have hF : ∀ k, ∃ S, SolutionOn S (F k) := by
    rintro (k | j)
    · exact hf k
    · obtain ⟨S,sol⟩ := hf (i j)
      exact ⟨S,(familyIff sol.1 _).mp (dilationFamily sol.1 (pos j) ((familyIff sol.1 _).mpr sol))⟩
  obtain ⟨S,hs,sol⟩ := commonAlphabet F hF
  obtain ⟨J',inst,⟨B⟩⟩ := Disc.articlePresentation F (fun k => converges (sol k))
  have z := subst_zero hs sol B ha lifted
  have row : LinearIndependent K (fun j => B.M (Sum.inl (a j))) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    apply Fintype.linearIndependent_iff.mp li c
    have co (j : J) : ((cl ∘ f) ∘ a) j = ∑ l, B.M (Sum.inl (a j)) l • rational.mkQ (F (B.a l)) :=
      (B.coordinates (Sum.inl (a j))).symm
    simp_rw [co,Finset.smul_sum,smul_smul]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro l _
    rw [← Finset.sum_smul]
    have Z := congrFun hc l
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at Z
    rw [Z,zero_smul]
  apply I6B.affine_inj _ (fun j => Disc.point embed α ha.2 (B.r (Sum.inl (a j)))) row
  rw [map_zero,← z,rename_rename,bind₁_rename]
  rfl

/-! ### Proposition 17.1 -/

/-- **Proposition 17.1** (Rank preservation and lifting; label `equivCL`). `y i` is `f_i(α)`; the first
clause says that these sums converge absolutely. The second clause is (1) ⇔ (2): `equality` is the
equality of Conjecture C at `α`, the list `h_j` is `V_{n_j} f_{i_j}` with `n_j ≥ 1`, and `Q` has the
variables `Y` (`Sum.inl`) and `Z` (`Sum.inr`); see `IsLift` for the three conditions on `Q`. The third
clause is the last sentence: if (1) holds, `Q` can be taken without the variables `Z`.
Difference: classes are taken in `K[[z]]` modulo rational functions, not in `K((z))/K(z)`, which
gives the same dimension for power series.
Difference: `Q(z, f, h) = 0` is read in `K((z))`. -/
theorem proposition_17_1 {I : Type} [Fintype I] (f : I → Series)
    (hf : ∀ i, ∃ S, SolutionOn S (f i)) (α : K) (nz : α ≠ 0) (lt : ‖embed α‖ < 1) :
    let y : I → ℂ := fun i => ∑' n, embed (PowerSeries.coeff n (f i)) * embed α ^ n
    let equality : Prop := Algebra.trdeg K (IntermediateField.adjoin K (Set.range y)) =
      (Module.finrank K (Submodule.span K (Set.range fun i => cl (f i))) : Cardinal)
    (∀ i, Summable fun n => ‖embed (PowerSeries.coeff n (f i)) * embed α ^ n‖) ∧
    (equality ↔ ∀ P : MvPolynomial I K, aeval y P = 0 →
      ∃ (s : ℕ) (n : Fin s → ℕ) (i : Fin s → I), (∀ j, 1 ≤ n j) ∧
        ∃ Q : MvPolynomial (I ⊕ Fin s) (RatFunc K),
          IsLift (Sum.elim f fun j => V (n j) (f (i j))) α Q (rename Sum.inl P)) ∧
    (equality → ∀ P : MvPolynomial I K, aeval y P = 0 →
      ∃ Q : MvPolynomial I (RatFunc K), IsLift f α Q P) := by
  intro y equality
  have ha : InDisc α := ⟨nz,lt⟩
  have conv (i : I) : Converges (f i) := by
    obtain ⟨S,sol⟩ := hf i
    exact converges sol
  have v : Values f α y := fun i => (conv i _ lt).of_norm.hasSum
  obtain ⟨J,inst,⟨B⟩⟩ := Disc.articlePresentation f conv
  have poly (h : equality) (P : MvPolynomial I K) (rel : aeval y P = 0) : PolyLift f α P :=
    lift_of_independent B ha (independent_of_rank v B.a B.span_eq B.independent h) P rel
  refine ⟨fun i => conv i _ lt,⟨fun h P rel => ?_,fun h => ?_⟩,fun h P rel => ?_⟩
  · obtain ⟨Q,h₁,h₂⟩ := poly h P rel
    refine ⟨0,Fin.elim0,Fin.elim0,fun j => j.elim0,_,
      isLift_of_poly (Q := rename Sum.inl Q) ?_ ?_⟩
    · rw [map_rename,h₁]
    · rw [functionEval,eval₂Hom_rename]
      exact h₂
  · have ai := independent_of_lifts hf ha B.a B.independent y (fun P rel => by
      obtain ⟨s,n,i,pos,Q,hQ⟩ := h P rel
      exact ⟨s,n,i,pos,poly_of_isLift hQ⟩)
    change _ = (classRank f : Cardinal)
    rw [fieldReduction v B.a B.span_eq,independentDegree ai,classRank,
      ← show _ = Submodule.span K (Set.range (cl ∘ f)) from B.span_eq,
      finrank_span_eq_card B.independent]
  · obtain ⟨Q,h₁,h₂⟩ := poly h P rel
    exact ⟨_,isLift_of_poly h₁ h₂⟩

end CandidateI.EquivCL
