import ArticleOne.I4ContactoFirstMinorPolynomial
import Exact.MixedBlock

open ArticleI MvPolynomial Finset
open scoped Classical
namespace I4Contacto
noncomputable section

variable {Y : Type} [Fintype Y] {h d p k r : ℕ} {y : Y → Series}

omit [Fintype Y] in
/-- Rotation of a fixed coordinate with a polynomial denominator nonzero at zero. -/
theorem rotatedUnitCoordinate (g : Rot p) (fix : ∀ i, y i ∈ fixedMod p) (i : Y) (d : ℕ) :
    ∃ (m : ℕ) (u : Polynomial K) (F : ℕ → Form Y), u.eval 0 ≠ 0 ∧ ∀ l ≤ d, Degrees m d (F l) ∧
      aeval (assign PowerSeries.X y) (F l) = (u : Series) * rotate g (y i) ^ l := by
  obtain ⟨N,D,h0,eq⟩ := fix i g
  let A := inZ Y D * X (some i) + inZ Y N
  let b := D.natDegree + N.natDegree
  have deg : Degrees b 1 A := degreesAdd
    (degreesRaise (degreesMul (degreesInZ D) (degreesVariable i)) (by unfold b;omega) le_rfl)
    (degreesRaise (degreesInZ N) (by unfold b;omega) (by decide))
  have ev : aeval (assign PowerSeries.X y) A = (D:Series) * rotate g (y i) := by
    rw [show A = _ from rfl,map_add,map_mul,atFixedZ,atFixedZ,aeval_X,assign,← eq,mul_sub]
    ring
  refine ⟨b*d+D.natDegree*d,D^d,fun l => A^l * inZ Y D^(d-l),?_,?_⟩
  · rw [Polynomial.eval_pow]
    exact pow_ne_zero _ h0
  intro l le
  refine ⟨degreesRaise (degreesMul (degreesPow deg l) (degreesPow (degreesInZ D) (d-l)))
    (Nat.add_le_add (Nat.mul_le_mul_left _ le) (Nat.mul_le_mul_left _ (Nat.sub_le _ _)))
    (by simpa),?_⟩
  rw [map_mul,map_pow,map_pow,ev,atFixedZ,Polynomial.coe_pow,mul_pow,mul_right_comm,← pow_add,Nat.add_sub_of_le le]

theorem rotatedUnitCoefficient (g : Rot p) (fix : ∀ i, y i ∈ fixedMod p) (hy : contactList y)
    (d : ℕ) :
    ∃ (m : ℕ) (u : Polynomial K), u.eval 0 ≠ 0 ∧ ∀ h : ℕ, ∀ P : Form Y, P ≠ 0 → Degrees h d P →
      ∃ Q : Form Y, Q ≠ 0 ∧ Degrees (h+m) (Fintype.card Y*d) Q ∧
        aeval (assign PowerSeries.X y) Q = (u : Series) * rotate g (aeval (assign PowerSeries.X y) P) := by
  choose b U F nz good using fun i => rotatedUnitCoordinate g fix i d
  let m := univ.sup b
  let u : Polynomial K := ∏ i, U i
  have unit : u.eval 0 ≠ 0 := by
    rw [show u = _ from rfl,Polynomial.eval_prod]
    exact prod_ne_zero_iff.mpr (fun i _ => nz i)
  have cast : (u : Series) = ∏ i, (U i : Series) :=
    map_prod Polynomial.coeToPowerSeries.ringHom U univ
  refine ⟨Fintype.card Y*m,u,unit,?_⟩
  intro h P ne deg
  let T (a : Option Y →₀ ℕ) : Form Y :=
    C (P.coeff a * (rootVal p g)^a none) * X none ^ a none * ∏ i, F i (a (some i))
  have value : aeval (assign PowerSeries.X y) (∑ a ∈ P.support, T a) =
      (u : Series) * rotate g (aeval (assign PowerSeries.X y) P) := by
    rw [map_sum,testExpansion,map_sum,Finset.mul_sum]
    apply sum_congr rfl
    intro a ha
    unfold T
    rw [map_mul,map_mul,aeval_C,map_pow,aeval_X,assign,map_prod,map_smul]
    simp only [fun i => (good i _ (coordBound deg ha i)).2,prod_mul_distrib]
    change PowerSeries.C _ * _ * _  = (u : Series) * (_ • PowerSeries.rescale (rootVal p g) (_ * _))
    simp only [powers,PowerSeries.smul_eq_C_mul,map_mul,map_pow,rotate,map_prod,PowerSeries.rescale_X,mul_pow,LinearMap.coe_mk,AddHom.coe_mk]
    rw [cast]
    ring
  refine ⟨_,?_,?_,value⟩
  · intro z
    have hu : (u : Series) ≠ 0 := by
      rw [Ne,Polynomial.coe_eq_zero_iff]
      exact fun e => unit (by rw [e,Polynomial.eval_zero])
    rw [z,map_zero,eq_comm] at value
    have v := congrArg (rotate g⁻¹) ((mul_eq_zero.mp value).resolve_left hu)
    rw [← rotateMul,inv_mul_cancel,rotateOne,map_zero] at v
    obtain ⟨_,e⟩ := hy d
    obtain ⟨n,_,c⟩ := e h P ne deg
    exact c (by rw [v,map_zero])
  · apply degreesSum
    intro a ha
    have bd : Degrees h 0 (C (P.coeff a * (rootVal p g)^a none) * X none ^ a none : Form Y) :=
      degreesRaise (degreesMul (degreesConst (h:=0) (d:=0) _) (degreesPow degreesZ _))
        (by simpa using (deg a ha).1) (by simp)
    have t := degreeProd univ (fun i => F i (a (some i))) (fun i =>
      degreesRaise (good i _ (coordBound deg ha i)).1 (show b i ≤ m from le_sup (mem_univ _)) le_rfl)
    simpa [T] using degreesMul bd t

/-- Rotation produces polynomial equations before passage to any precision
quotient. The witnesses (U_i) are units at the origin and are chosen for the
whole degree class. Each equation uses only its own private block. -/
theorem rotatedMinorEquations (g : Fin (k+1) → Rot p) (fix : ∀ i, y i ∈ fixedMod p)
    (hy : contactList y) (f : Fin (r+1) → Series) (d : ℕ) :
    let J := Blocks (k+1) r
    ∃ (m : ℕ) (U : Fin (k+1) → Polynomial K), (∀ j, (U j).eval 0 ≠ 0) ∧
      ∀ (h : ℕ) (P : Form (Y ⊕ Fin (r+1))), Degrees h d P →
      (∃ a ∈ P.support, ∃ i, a (some (.inr i)) ≠ 0) →
      ∃ E : Fin (k+1) → MinorRing Y J,
        privateSystem (Ideal.span (Set.range E)) (minorZ Y J) minorSlow minorPrivate
          (h+m) (Fintype.card Y*d+d) ∧
        ∀ j, aeval (assign PowerSeries.X (Sum.elim y (privateRows g f))) (E j) =
          (U j : Series) * rotate (g j) (aeval (assign PowerSeries.X (Sum.elim y f)) P) := by
  choose b U unit step using fun j => rotatedUnitCoefficient (g j) fix hy d
  refine ⟨univ.sup b,U,unit,?_⟩
  intro h P deg active
  let J := Blocks (k+1) r
  let t (j : Fin (k+1)) := P.support.image (blockExp j ∘ privateExp)
  have ex (j : Fin (k+1)) (v : J → ℕ) (hv : v ∈ t j) := step j h (fibrePoly P j v)
    (by obtain ⟨a,ha,rfl⟩ := mem_image.mp hv; exact fibreNonzero ha j) (fibreDegrees deg j v)
  choose! Q nz bound val using ex
  let E (j : Fin (k+1)) : MinorRing Y J :=
    ∑ v ∈ t j, aeval (assign (minorZ Y J) minorSlow) (Q j v) * powers minorPrivate v
  refine ⟨E,?_,?_⟩
  · intro j
    let π := Ideal.Quotient.mkₐ K (Ideal.span (Set.range E))
    refine ⟨t j,Q j,?_,nz j,?_,?_,?_,?_⟩
    · obtain ⟨a,ha,i,hi⟩ := active
      exact ⟨_,mem_image_of_mem (blockExp j ∘ privateExp) ha,
        fun e => hi (by simpa [blockExp,privateExp] using congrFun e (j,i))⟩
    · intro v hv
      exact degreesRaise (bound j v hv) (Nat.add_le_add_left (le_sup (mem_univ j)) _) (by omega)
    · intro v hv u
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hv
      change (if u.1 = j then a (some (.inr u.2)) else 0) ≤ _
      have := coordBound deg ha (.inr u.2)
      split <;> omega
    · intro v hv u ne
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hv
      exact ite_eq_right (fun e => (ne e).elim)
    · have eq : π (E j) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨j,rfl⟩)
      change (∑ v ∈ t j, aeval (assign (π (minorZ Y J)) (π ∘ minorSlow)) (Q j v) *
        powers (π ∘ minorPrivate) v) = 0
      rw [show E j = _ from rfl,map_sum] at eq
      refine Eq.trans ?_ eq
      apply sum_congr rfl
      intro v _
      have coef := @assignMap Y (MinorRing Y J) (MinorRing Y J ⧸ Ideal.span (Set.range E))
        inferInstance inferInstance inferInstance inferInstance π (minorZ Y J) minorSlow (Q j v)
      rw [map_mul,coef]
      simp only [powers,map_prod,map_pow,Function.comp_apply] <;> rfl
  · intro j
    have e : aeval (assign PowerSeries.X (Sum.elim y (privateRows g f))) (E j) =
        ∑ v ∈ t j, aeval (assign PowerSeries.X y) (Q j v) * powers (privateRows g f) v := by
      rw [show E j = _ from rfl,map_sum]
      apply sum_congr rfl
      intro v _
      rw [map_mul,minorSlowEval]
      simp [powers,minorPrivate,assign]
    rw [e,← fibreSum y f P j,map_sum,Finset.mul_sum]
    apply sum_congr rfl
    intro v hv
    rw [val j v hv]
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hv
    rw [Function.comp_apply,powersBlock,mul_assoc]
    have same : (fun i => blockExp j (privateExp a) (j,i)) = fun i => privateExp a (some i) := by
      funext i
      simp [blockExp]
    rw [same]
    exact congrArg ((U j : Series) * ·) (map_mul (PowerSeries.rescale (rootVal p (g j))) _ _).symm

end
end I4Contacto
