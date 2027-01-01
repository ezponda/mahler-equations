import RayAlgebraicRelationIdeal
import Mathlib.RingTheory.Nullstellensatz

/-! The relation-matrix existence argument in Lemma 8.8 of
Adamczewski--Faverjon. The coefficient field embeds into germs on a
cofinal part of the synchronized orbit. -/
namespace ArticleI.Manuscript
open Filter

set_option autoImplicit false

private theorem germUnitOfEventuallyNonzero {l : Filter ℕ}
    (f : ℕ → ℂ) (hn : ∀ᶠ t in l, f t ≠ 0) : IsUnit (Germ.ofFun f : Germ l ℂ) := by
  apply IsUnit.of_mul_eq_one (Germ.ofFun fun t => (f t)⁻¹)
  change (↑f : Germ l ℂ) * (↑(fun t => (f t)⁻¹) : Germ l ℂ) = 1
  rw [← Germ.coe_mul, ← Germ.coe_one, Germ.coe_eq]
  exact hn.mono fun t ht => mul_inv_cancel₀ ht

private noncomputable def algebraicOrbitPolynomialGerm {I : Type} (l : Filter ℕ)
    (points : ℕ → I → ℂ) : MvPolynomial I K →+* Germ l ℂ :=
  (Germ.coeRingHom l).comp
    { toFun := fun P t => MvPolynomial.eval₂ embed (points t) P
      map_zero' := by funext t; simp
      map_one' := by funext t; simp
      map_add' := by intro P Q; funext t; exact map_add (MvPolynomial.eval₂Hom embed (points t)) P Q
      map_mul' := by intro P Q; funext t; exact map_mul (MvPolynomial.eval₂Hom embed (points t)) P Q }

private noncomputable def algebraicOrbitFractionGerm {I : Type} (l : Filter ℕ)
    (points : ℕ → I → ℂ)
    (nonzero : ∀ P : MvPolynomial I K, P ≠ 0 →
      ∀ᶠ t in l, MvPolynomial.eval₂ embed (points t) P ≠ 0) :
    FractionRing (MvPolynomial I K) →+* Germ l ℂ :=
  IsLocalization.lift (M := nonZeroDivisors (MvPolynomial I K))
    (g := algebraicOrbitPolynomialGerm l points) fun P =>
      germUnitOfEventuallyNonzero _ (nonzero P (mem_nonZeroDivisors_iff_ne_zero.mp P.property))

private theorem det_germ_matrix {J : Type} [Fintype J] [DecidableEq J] {l : Filter ℕ}
    (B : ℕ → Matrix J J ℂ) :
    Matrix.det (fun i j => (Germ.ofFun fun t => B t i j : Germ l ℂ) : Matrix J J (Germ l ℂ)) =
      Germ.ofFun (fun t => (B t).det) := by
  let seq : Matrix J J (ℕ → ℂ) := fun i j t => B t i j
  have det_t (t : ℕ) : seq.det t = (B t).det :=
    (Pi.evalRingHom (fun _ : ℕ => ℂ) t).map_det seq
  have eq : seq.det = fun t => (B t).det := funext det_t
  exact ((Germ.coeRingHom l).map_det seq).symm.trans
    (congrArg (Germ.coeRingHom l) eq)

/-- Polynomial relations of an eventually invertible germ of matrices
have a common invertible zero over an algebraic closure of the
coefficient field. The auxiliary matrix satisfies all relations at
once, including those of unbounded degree. -/
theorem exists_algebraicOrbitRelationMatrix {F J : Type} [Field F] [Fintype J] [DecidableEq J]
    {l : Filter ℕ} [l.NeBot] (e : F →+* Germ l ℂ) (B : ℕ → Matrix J J ℂ)
    (invertible : ∀ᶠ t in l, (B t).det ≠ 0) :
    ∃ C : Matrix J J (AlgebraicClosure F), C.det ≠ 0 ∧
      ∀ P : MvPolynomial (J × J) F,
        MvPolynomial.eval₂ e (fun ij => Germ.ofFun fun t => B t ij.1 ij.2) P = 0 →
        MvPolynomial.aeval (fun ij => C ij.1 ij.2) P = 0 := by
  let g (ij : J × J) := (Germ.ofFun fun t => B t ij.1 ij.2 : Germ l ℂ)
  let f := MvPolynomial.eval₂Hom e g
  let L := RingHom.ker f
  let Y : Matrix J J (MvPolynomial (J × J) F) := fun i j => MvPolynomial.X (i, j)
  let d := Y.det
  have read : f d = Germ.ofFun (fun t => (B t).det) := by
    rw [show f d = (Y.map f).det from f.map_det Y]
    have entries : Y.map f = fun i j => (Germ.ofFun fun t => B t i j : Germ l ℂ) := by
      apply Matrix.ext
      intro i j
      change MvPolynomial.eval₂Hom e g (MvPolynomial.X (i, j)) = g (i, j)
      simp
    rw [entries]
    exact det_germ_matrix B
  have unit : IsUnit (f d) := by
    rw [read]
    exact germUnitOfEventuallyNonzero _ invertible
  have outside : d ∉ L.radical := by
    intro hd
    obtain ⟨n, hn⟩ := Ideal.mem_radical_iff.mp hd
    have zero : f (d ^ n) = 0 := hn
    rw [map_pow] at zero
    exact (unit.pow n).ne_zero zero
  have nv : d ∉ MvPolynomial.vanishingIdeal F (MvPolynomial.zeroLocus (AlgebraicClosure F) L) := by
    rw [MvPolynomial.vanishingIdeal_zeroLocus_eq_radical]
    exact outside
  classical
  by_contra fail
  apply nv
  intro x hx
  let C : Matrix J J (AlgebraicClosure F) := fun i j => x (i, j)
  have readD : MvPolynomial.aeval x d = C.det := by
    rw [show MvPolynomial.aeval x d = (Y.map (MvPolynomial.aeval x)).det from
      (MvPolynomial.aeval x).map_det Y]
    congr 1
    apply Matrix.ext
    intro i j
    change MvPolynomial.aeval x (MvPolynomial.X (i, j)) = x (i, j)
    simp
  rw [readD]
  by_contra nz
  apply fail
  refine ⟨C, nz, fun P eq => ?_⟩
  have relation := hx P (show P ∈ L from eq)
  have same : (fun ij : J × J => C ij.1 ij.2) = x := by
    funext ij
    simp [C]
  rwa [same]

private theorem rayPiecewiseSyndetic_neBot {Z : Set ℕ} (h : RayPiecewiseSyndetic Z) :
    (atTop ⊓ 𝓟 Z).NeBot := by
  apply inf_principal_neBot_iff.mpr
  intro U inTop
  obtain ⟨N, above⟩ := eventually_atTop.mp (show ∀ᶠ t in atTop, t ∈ U from inTop)
  obtain ⟨B, long⟩ := h.tail N
  obtain ⟨a, span⟩ := long 0
  obtain ⟨t, ⟨ht, hn⟩, _, _⟩ := span a le_rfl (by simp)
  exact ⟨t, above t hn, ht⟩

/-- At the actual reciprocal orbit, every piecewise syndetic index
set admits a relation matrix over an algebraic closure of K(z) for
each determinant-nonvanishing trajectory. -/
theorem exists_reciprocalRayRelationMatrix (subspace : RationalPadicSubspaceTheorem)
    {I J : Type} [Fintype I] [Nonempty I] [Fintype J] [DecidableEq J]
    (q : I → ℕ) (hq : ∀ i, 2 ≤ q i)
    (independent : ∀ i j, i ≠ j → ∀ m n : ℕ, 0 < m → 0 < n → q i ^ m ≠ q j ^ n)
    (k : I → ℕ → ℕ) (E : ℕ)
    (error : ∀ t i, |(k i t : ℝ) - t / Real.log (q i : ℝ)| ≤ E)
    (b : ℕ) (hb : 2 ≤ b) (Z : Set ℕ) (large : RayPiecewiseSyndetic Z)
    (B : ℕ → Matrix J J ℂ) (invertible : ∀ t ∈ Z, (B t).det ≠ 0) :
    let l := atTop ⊓ 𝓟 Z
    let points (t : ℕ) (i : I) := (b : ℂ)⁻¹ ^ (q i ^ k i t)
    ∃ (e : FractionRing (MvPolynomial I K) →+* Germ l ℂ)
      (C : Matrix J J (AlgebraicClosure (FractionRing (MvPolynomial I K)))),
      (∀ P : MvPolynomial I K, e (algebraMap _ _ P) =
        Germ.ofFun fun t => MvPolynomial.eval₂ embed (points t) P) ∧
      C.det ≠ 0 ∧ ∀ P : MvPolynomial (J × J) (FractionRing (MvPolynomial I K)),
        MvPolynomial.eval₂ e (fun ij => Germ.ofFun fun t => B t ij.1 ij.2) P = 0 →
        MvPolynomial.aeval (fun ij => C ij.1 ij.2) P = 0 := by
  let l := atTop ⊓ 𝓟 Z
  let points (t : ℕ) (i : I) := (b : ℂ)⁻¹ ^ (q i ^ k i t)
  have : l.NeBot := rayPiecewiseSyndetic_neBot large
  have bb : (1 : ℝ) < b := by exact_mod_cast (show 1 < b by omega)
  have nonzero (P : MvPolynomial I K) (hn : P ≠ 0) :
      ∀ᶠ t in l, MvPolynomial.eval₂ embed (points t) P ≠ 0 := by
    have atTopNonzero := scalarAlgebraicPolynomialEventuallyNonzero subspace q hq independent
      k E error (b : ℝ)⁻¹ (inv_pos.mpr (zero_lt_one.trans bb)) (inv_lt_one_of_one_lt₀ bb) P hn
    have localized := atTopNonzero.filter_mono (show l ≤ atTop from inf_le_left)
    simpa only [points, Complex.ofReal_inv, Complex.ofReal_natCast] using localized
  let e := algebraicOrbitFractionGerm l points nonzero
  have determinant : ∀ᶠ t in l, (B t).det ≠ 0 := by
    exact (show ∀ᶠ t in 𝓟 Z, (B t).det ≠ 0 from invertible).filter_mono inf_le_right
  obtain ⟨C, cn, relations⟩ := exists_algebraicOrbitRelationMatrix e B determinant
  exact ⟨e, C, fun P => IsLocalization.lift_eq _ P, cn, relations⟩

end ArticleI.Manuscript
