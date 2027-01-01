import CandidateII.Local.EachBlock
import CandidateII.Local.FiniteMap

/-!
# Lemma 3.4 with a choice of the data in each block (Article II, `norm:diag`)

In the article the polynomials `P, Q` of Lemma 3.1, the set of starting sites and the length `N` are chosen for each
block. A row of `Φ` at a block has only inputs from the same block. So the statements on the rows, `scalar_row` and
`positive_row`, are used in each block, and `G`, `Φ`, `L` are products over the blocks. This module gives the
statements on the whole maps for a finite family `S b` of systems (`BlockSystem`):

* `maps_finite_each_block`: `Φ` and `L` are finite maps of the affine space of all the variables over `k = C(x)`.
* `maps_surjective_each_block`: they are surjective on the points over `Ω`.
* `fibre_isomorphism_each_block`: with the scalar variables kept as inputs, `Y ↦ (πY, Φ(Y)_{j>0})` is a polynomial
  automorphism of the affine space over `k`, and so is the map for `L`.
* `fibre_points_each_block`: for a fixed scalar input and every `y` in the fibre over the resulting scalar output there
  is exactly one point of `G` over `Ω` with this scalar input and image `y`.

Difference: as in `FiniteMap`: the coordinates are the ones before the change by the Moore matrix, which is linear and
invertible on each level and keeps the order of a variable. No external input.
-/

set_option autoImplicit false

noncomputable section
namespace CandidateII.Local
open II105 II106 II150 II151 II153 II154 II155 II156 II159 II162 MvPolynomial
open CandidateII.Joint.Long (NonzeroWeights)
open scoped Classical

section Product
variable {F : Type} [Field F] {β : Type} {n : β → ℕ}

/-- The product of maps given by polynomials. -/
def productMap (p : ∀ b, Fin (n b) → MvPolynomial (Fin (n b)) F) (z : Σ b, Fin (n b)) :
    MvPolynomial (Σ b, Fin (n b)) F := rename (Sigma.mk z.1) (p z.1 z.2)

theorem aeval_productMap (p : ∀ b, Fin (n b) → MvPolynomial (Fin (n b)) F) (b : β) (P : MvPolynomial (Fin (n b)) F) :
    aeval (productMap p) (rename (Sigma.mk b) P) = rename (Sigma.mk b) (aeval (p b) P) := by
  induction P using MvPolynomial.induction_on with
  | C c => rw [rename_C, aeval_C, aeval_C, algebraMap_eq, algebraMap_eq, rename_C]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p k ih =>
    rw [map_mul, map_mul, map_mul, map_mul, ih, rename_X, aeval_X, aeval_X]
    rfl

/-- A finite product of finite maps is finite. -/
theorem productMap_finite [Finite β] (p : ∀ b, Fin (n b) → MvPolynomial (Fin (n b)) F)
    (h : ∀ b, (aeval (R := F) (p b)).toRingHom.Finite) : (aeval (R := F) (productMap p)).toRingHom.Finite := by
  refine RingHom.IsIntegral.to_finite (fun P => ?_) (RingHom.FiniteType.of_comp_finiteType
    (f := (MvPolynomial.C : F →+* MvPolynomial (Σ b, Fin (n b)) F)) ?_)
  · induction P using MvPolynomial.induction_on with
    | C c =>
      have e : (MvPolynomial.C c : MvPolynomial (Σ b, Fin (n b)) F) =
          (aeval (R := F) (productMap p)).toRingHom (MvPolynomial.C c) := (aeval_C _ _).symm
      rw [e]
      exact RingHom.isIntegralElem_map _
    | add p q hp hq => exact hp.add _ hq
    | mul_X P z ih =>
      refine ih.mul _ ?_
      obtain ⟨b, k⟩ := z
      obtain ⟨f, f1, f2⟩ := (h b).to_isIntegral (X k)
      refine ⟨f.map (rename (R := F) (Sigma.mk b : _ → Σ b, Fin (n b))).toRingHom, f1.map _, ?_⟩
      have c : (aeval (R := F) (productMap p)).toRingHom.comp
          (rename (R := F) (Sigma.mk b : _ → Σ b, Fin (n b))).toRingHom =
          (rename (R := F) (Sigma.mk b : _ → Σ b, Fin (n b))).toRingHom.comp (aeval (R := F) (p b)).toRingHom :=
        RingHom.ext fun Q => aeval_productMap p b Q
      have e : (X ⟨b, k⟩ : MvPolynomial (Σ b, Fin (n b)) F) =
          (rename (R := F) (Sigma.mk b : _ → Σ b, Fin (n b))).toRingHom (X k) := (rename_X _ _).symm
      rw [Polynomial.eval₂_map, c, e, ← Polynomial.hom_eval₂, f2, map_zero]
  · have e : (aeval (R := F) (productMap p)).toRingHom.comp MvPolynomial.C =
        algebraMap F (MvPolynomial (Σ b, Fin (n b)) F) := RingHom.ext fun c => aeval_C _ _
    rw [e]
    exact RingHom.finiteType_algebraMap.mpr inferInstance

/-- Inverse polynomials of a product of maps. -/
theorem productMap_inverse (p : ∀ b, Fin (n b) → MvPolynomial (Fin (n b)) F)
    (h : ∀ b, ∃ Q : Fin (n b) → MvPolynomial (Fin (n b)) F, (∀ k, aeval (p b) (Q k) = X k) ∧
      ∀ k, aeval Q (p b k) = X k) :
    ∃ Q : (Σ b, Fin (n b)) → MvPolynomial (Σ b, Fin (n b)) F, (∀ z, aeval (productMap p) (Q z) = X z) ∧
      ∀ z, aeval Q (productMap p z) = X z := by
  choose Q h1 h2 using h
  refine ⟨productMap Q, fun z => ?_, fun z => ?_⟩
  · rw [productMap, aeval_productMap, h1, rename_X]
  · rw [productMap, aeval_productMap, h2, rename_X]

end Product

variable {K L : Type} [Field K] [CharZero K] [NormedField L]
    {l q : ℕ} [hp : Fact l.Prime] [NormedAlgebra ℚ_[l] L] {I : Type} {G : I → Type}
    {t : Data l q I G} {j : K →+* L} {N : I → Set (K × K)} {C : Type} [Field C] [Algebra (ZMod l) C]
    {w : Setup C q} {β : Type} (S : β → BlockSystem t j N C w)

/-- The coordinates of `Φ`, as polynomials over `k`. -/
def coordsEach (z : Var S) : MvPolynomial (Var S) (RatFunc C) := rename (Sigma.mk z.1) ((S z.1).r.coords z.2)

/-- The coordinates of `L`, as polynomials over `k`. -/
def linearCoordsEach (z : Var S) : MvPolynomial (Var S) (RatFunc C) :=
  rename (Sigma.mk z.1) (linearCoords (S z.1).g (S z.1).r z.2)

/-- `Φ` on the points over `Ω`. -/
def phiEach (x : Var S → O C) (z : Var S) : O C := eval₂Hom (II155.i C) x (coordsEach S z)

/-- `L` on the points over `Ω`. -/
def linearEach (x : Var S → O C) (z : Var S) : O C := eval₂Hom (II155.i C) x (linearCoordsEach S z)

theorem phiEach_block (x : Var S → O C) (z : Var S) :
    phiEach S x z = act (II155.i C) (S z.1).r (fun i => x ⟨z.1, i⟩) z.2 := eval₂Hom_rename _ _ _ _

theorem linearEach_block (x : Var S → O C) (z : Var S) :
    linearEach S x z = linearMap (S z.1).g (S z.1).r w (fun i => x ⟨z.1, i⟩) z.2 :=
  (eval₂Hom_rename _ _ _ _).trans (linearCoords_eval (S z.1).g (S z.1).r w _ z.2)

/-- `L ∘ σ` is the map whose iterates define `K_r`. -/
theorem linearEach_step (k : Var S → O C) : linearEach S (w.σ ∘ k) = stepEach S k := by
  funext z
  rw [linearEach_block, stepEach]
  have e : w.world.σ.symm ∘ (fun i => (w.σ ∘ k) ⟨z.1, i⟩) = fun i => k ⟨z.1, i⟩ :=
    funext fun i => w.σ.symm_apply_apply _
  rw [linearMap, e]

/-- The scalar variables together with the coordinates of positive order of a map. -/
def fibreMapEach (p : Var S → MvPolynomial (Var S) (RatFunc C)) (z : Var S) : MvPolynomial (Var S) (RatFunc C) :=
  if orderOf S z = 0 then X z else p z

variable [CharP C l]

/-- **Lemma 3.4, finiteness**, for all the blocks. -/
theorem maps_finite_each_block [Finite β] (cop : Nat.Coprime q l) (hab : NonzeroWeights C t) :
    (aeval (R := RatFunc C) (coordsEach S)).toRingHom.Finite ∧
      (aeval (R := RatFunc C) (linearCoordsEach S)).toRingHom.Finite :=
  ⟨productMap_finite (fun b => (S b).r.coords) fun b =>
      (maps_finite (S b).g (S b).a (S b).gp (S b).r (S b).rep cop hab).1,
    productMap_finite (fun b => linearCoords (S b).g (S b).r) fun b =>
      (maps_finite (S b).g (S b).a (S b).gp (S b).r (S b).rep cop hab).2⟩

omit [CharP C l] in
theorem fibreMapEach_product (p : ∀ b, Fin (S b).g.columns.dim → MvPolynomial (Fin (S b).g.columns.dim) (RatFunc C)) :
    fibreMapEach S (fun z => rename (Sigma.mk z.1) (p z.1 z.2)) = productMap fun b => fibreMap (S b).g (p b) := by
  funext z
  have same : (S z.1).g.columns.order (II169.col (S z.1).g.columns z.2) = orderOf S z := rfl
  change (if orderOf S z = 0 then X z else rename (Sigma.mk z.1) (p z.1 z.2)) = rename (Sigma.mk z.1)
    (if (S z.1).g.columns.order (II169.col (S z.1).g.columns z.2) = 0 then X z.2 else p z.1 z.2)
  rw [same]
  by_cases h : orderOf S z = 0
  · rw [ite_eq_left h, ite_eq_left h, rename_X]
  · rw [ite_eq_right h, ite_eq_right h]

omit [CharP C l] in
/-- Unique points in the fibres of a product of maps. -/
theorem fibre_points_product (f : ∀ b, (Fin (S b).g.columns.dim → O C) → Fin (S b).g.columns.dim → O C)
    (Φ : (Var S → O C) → Var S → O C) (e : ∀ x z, Φ x z = f z.1 (fun i => x ⟨z.1, i⟩) z.2) (x₀ y : Var S → O C)
    (h : ∀ b, (∀ k, orderOf S ⟨b, k⟩ = 0 → y ⟨b, k⟩ = f b (fun i => x₀ ⟨b, i⟩) k) →
      ∃! x : Fin (S b).g.columns.dim → O C, (∀ k, orderOf S ⟨b, k⟩ = 0 → x k = x₀ ⟨b, k⟩) ∧
        f b x = fun i => y ⟨b, i⟩)
    (hy : ∀ z, orderOf S z = 0 → y z = Φ x₀ z) :
    ∃! x : Var S → O C, (∀ z, orderOf S z = 0 → x z = x₀ z) ∧ Φ x = y := by
  choose x hx ux using fun b => h b fun k hk => (hy ⟨b, k⟩ hk).trans (e x₀ ⟨b, k⟩)
  refine ⟨fun z => x z.1 z.2, ⟨fun z hz => (hx z.1).1 z.2 hz, funext fun z => ?_⟩, fun x' hx' => funext fun z => ?_⟩
  · exact (e _ z).trans (congrFun (hx z.1).2 z.2)
  · exact congrFun (ux z.1 (fun i => x' ⟨z.1, i⟩) ⟨fun k hk => hx'.1 ⟨z.1, k⟩ hk, funext fun k =>
      (e x' ⟨z.1, k⟩).symm.trans (congrFun hx'.2 ⟨z.1, k⟩)⟩) z.2

/-- **Lemma 3.4, fibres, as polynomial maps**, for all the blocks. -/
theorem fibre_isomorphism_each_block (cop : Nat.Coprime q l) (hab : NonzeroWeights C t) :
    (∃ Q : Var S → MvPolynomial (Var S) (RatFunc C),
        (∀ z, aeval (fibreMapEach S (coordsEach S)) (Q z) = X z) ∧
        ∀ z, aeval Q (fibreMapEach S (coordsEach S) z) = X z) ∧
      ∃ Q : Var S → MvPolynomial (Var S) (RatFunc C),
        (∀ z, aeval (fibreMapEach S (linearCoordsEach S)) (Q z) = X z) ∧
        ∀ z, aeval Q (fibreMapEach S (linearCoordsEach S) z) = X z := by
  have h (b : β) := fibre_isomorphism (S b).g (S b).a (S b).gp (S b).r (S b).rep cop hab
  have e1 : fibreMapEach S (coordsEach S) = _ := fibreMapEach_product S fun b => (S b).r.coords
  have e2 : fibreMapEach S (linearCoordsEach S) = _ := fibreMapEach_product S fun b => linearCoords (S b).g (S b).r
  rw [e1, e2]
  exact ⟨productMap_inverse _ fun b => (h b).1, productMap_inverse _ fun b => (h b).2⟩

/-- **Lemma 3.4, fibres, on points over `Ω`**, for all the blocks. -/
theorem fibre_points_each_block (cop : Nat.Coprime q l) (hab : NonzeroWeights C t) (x₀ y : Var S → O C) :
    ((∀ z, orderOf S z = 0 → y z = phiEach S x₀ z) →
      ∃! x : Var S → O C, (∀ z, orderOf S z = 0 → x z = x₀ z) ∧ phiEach S x = y) ∧
    ((∀ z, orderOf S z = 0 → y z = linearEach S x₀ z) →
      ∃! x : Var S → O C, (∀ z, orderOf S z = 0 → x z = x₀ z) ∧ linearEach S x = y) := by
  have h (b : β) := fibre_points (S b).g (S b).a (S b).gp (S b).r (S b).rep w cop hab
    (fun i => x₀ ⟨b, i⟩) fun i => y ⟨b, i⟩
  exact ⟨fibre_points_product S (fun b => act (II155.i C) (S b).r) _ (phiEach_block S) x₀ y fun b => (h b).1,
    fibre_points_product S (fun b => linearMap (S b).g (S b).r w) _ (linearEach_block S) x₀ y fun b => (h b).2⟩

variable [IsAlgClosed C]

/-- **Lemma 3.4, surjectivity**, for all the blocks. -/
theorem maps_surjective_each_block (cop : Nat.Coprime q l) (hab : NonzeroWeights C t) :
    Function.Surjective (phiEach S) ∧ Function.Surjective (linearEach S) := by
  have h (b : β) := maps_surjective (S b).g (S b).a (S b).gp (S b).r (S b).rep w cop hab
  refine ⟨fun y => ?_, fun y => ?_⟩
  · choose x hx using fun b => (h b).1 fun i => y ⟨b, i⟩
    exact ⟨fun z => x z.1 z.2, funext fun z => (phiEach_block S _ z).trans (congrFun (hx z.1) z.2)⟩
  · choose x hx using fun b => (h b).2 fun i => y ⟨b, i⟩
    exact ⟨fun z => x z.1 z.2, funext fun z => (linearEach_block S _ z).trans (congrFun (hx z.1) z.2)⟩

end CandidateII.Local
