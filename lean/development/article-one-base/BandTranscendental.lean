import BandEndpoint
import ConvexSupport
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.AlgebraicClosure

/-! A nonbinomial factor cannot kill a nontrivial Laurent character. -/
namespace ArticleI.Manuscript
open Finset MvPolynomial

-- Retain the argument order of the coefficient shorthand used by these proofs.
local syntax:max "mvCoeff " term:arg term:arg : term
macro_rules | `(mvCoeff $a $p) => `(AddMonoidAlgebra.coeff $p $a)

open scoped Classical

local instance : IsAlgClosed K := by
  let _ : IsAlgClosure ℚ (algebraicClosure ℚ ℂ) := algebraicClosure.isAlgClosure ℚ ℂ
  exact IsAlgClosure.isAlgClosed ℚ

/-- A factor with constant term nonzero has no width in any direction
orthogonal to the difference of the two monomials. -/
theorem bandBinomialDivisorWeight {S : Type} (P Q : MvPolynomial S K)
    (P0 : P.coeff 0 ≠ 0) (Qnz : Q ≠ 0) (a b : S →₀ ℕ) (k : K)
    (eq : P*Q = monomial a 1 - monomial b k) (w : S → ℝ)
    (same : Finsupp.weight w a = Finsupp.weight w b) :
    ∀ c ∈ P.support, Finsupp.weight w c = 0 := by
  have hz : 0 ∈ P.support := mem_support_iff.mpr P0
  have Pnz : P ≠ 0 := support_nonempty.mp ⟨0,hz⟩
  have supp (c : S →₀ ℕ) (hc : c ∈ (P*Q).support) : c = a ∨ c = b := by
    by_contra no
    push Not at no
    exact (mem_support_iff.mp hc) (by rw [eq,coeff_sub]; simp [coeff_monomial,no.1.symm,no.2.symm])
  have wt (c : S →₀ ℕ) (hc : c ∈ (P*Q).support) :
      Finsupp.weight w c = Finsupp.weight w a := by
    rcases supp c hc with h|h
    · rw [h]
    · rw [h,same]
  obtain ⟨i,hi,upper⟩ := ArticleI.ConvexSupport.maximumProduct w P Q Pnz Qnz
  obtain ⟨j,hj,lower⟩ := ArticleI.ConvexSupport.maximumProduct (fun p => -w p) P Q Pnz Qnz
  obtain ⟨d,hd⟩ := support_nonempty.mpr Qnz
  have negW (a : S →₀ ℕ) : Finsupp.weight (fun p => -w p) a = -(Finsupp.weight w a) := by
    simp [Finsupp.weight_apply,Finsupp.sum_neg]
  have exactWeight (c : S →₀ ℕ) (hc : c ∈ P.support) :
      Finsupp.weight w c + Finsupp.weight w d = Finsupp.weight w a := by
    have up := upper c hc d hd
    have low := lower c hc d hd
    rw [wt i hi] at up
    simp_rw [negW] at low
    rw [wt j hj] at low
    linarith
  intro c hc
  have zero := exactWeight 0 hz
  rw [map_zero,zero_add] at zero
  linarith [exactWeight c hc]

private theorem bandPrimitiveMultiple (S : Alphabet) (u a : S →₀ ℕ)
    (primitive : ∀ k : ℕ, (∀ p : S, k ∣ u p) → k = 1)
    (cross : ∀ i j, a i * u j = u i * a j) : a = (univ.gcd fun p : S => a p) • u := by
  classical
  have gu : univ.gcd (fun p : S => u p) = 1 :=
    primitive _ (fun p => Finset.gcd_dvd (mem_univ p))
  ext p
  have e : univ.gcd (fun q : S => a p * u q) = univ.gcd (fun q : S => u p * a q) :=
    congrArg (fun f : S → ℕ => univ.gcd f) (funext (cross p))
  simp only [Finset.gcd_mul_left,gu,mul_one] at e
  have e1 : normalize (a p) = normalize (u p * univ.gcd (fun q : S => a q)) := by
    rw [normalize_mul,Finset.normalize_gcd]
    exact e
  have e' := normalize_eq_normalize_iff.mp e1
  change a p = (univ.gcd fun p : S => a p) * u p
  rw [mul_comm]
  exact Nat.dvd_antisymm e'.1 e'.2

/-- The irreducible divisor of a binomial has at most two terms when its
constant coefficient is nonzero. The proof first reduces its support
to one primitive ray, and then uses a univariate root over `K`. -/
theorem bandIrreducibleBinomialDivisor (S : Alphabet) (P : MvPolynomial S K)
    (irr : Irreducible P) (regular : constantCoeff P ≠ 0)
    (a b : S →₀ ℕ) (different : a ≠ b) (k : K)
    (divides : P ∣ monomial a 1 - monomial b k) : P.support.card ≤ 2 := by
  classical
  obtain ⟨Q,eq⟩ := divides
  have nz : (monomial a 1 - monomial b k : MvPolynomial S K) ≠ 0 := by
    intro zero
    have e := congrArg (fun Q => AddMonoidAlgebra.coeff Q a) zero
    simp [coeff_monomial,different,different.symm] at e
  have Qnz : Q ≠ 0 := fun z => nz (by rw [eq,z,mul_zero])
  have coeff0 : P.coeff 0 ≠ 0 := regular
  let Δ (p : S) : ℝ := (a p : ℝ) - (b p : ℝ)
  have d0 : ∃ p, Δ p ≠ 0 := by
    by_contra no
    push Not at no
    apply different
    ext p
    exact_mod_cast sub_eq_zero.mp (no p)
  obtain ⟨p,hp⟩ := d0
  have linear (c : S →₀ ℕ) (hc : c ∈ P.support) (i j : S) :
      Δ i * c j = Δ j * c i := by
    let w : S → ℝ := Pi.single j (Δ i) - Pi.single i (Δ j)
    have weight (u : S →₀ ℕ) : Finsupp.weight w u = Δ i * u j - Δ j * u i := by
      rw [Finsupp.weight_eq_sum]
      simp only [w,Pi.sub_apply,nsmul_sub,sum_sub_distrib]
      rw [← Finsupp.weight_eq_sum,← Finsupp.weight_eq_sum,Finsupp.weight_single_index,
        Finsupp.weight_single_index]
      simp [nsmul_eq_mul,mul_comm]
    have same : Finsupp.weight w a = Finsupp.weight w b := by rw [weight,weight]; dsimp [Δ]; ring
    have z := bandBinomialDivisorWeight P Q coeff0 Qnz a b k eq.symm w same c hc
    rwa [weight,sub_eq_zero] at z
  have ex : ∃ h ∈ P.support, h ≠ 0 := by
    by_contra no
    push Not at no
    apply irr.not_isUnit
    rw [eq_monomial_of_support_subset_singleton no,monomial_zero']
    exact (isUnit_iff_ne_zero.mpr coeff0).map C
  obtain ⟨h,hh,hn⟩ := ex
  have hp0 : h p ≠ 0 := by
    intro zero
    apply hn
    ext j
    have e := linear h hh p j
    simpa [zero,hp] using e
  obtain ⟨g,u,gp,un,hg,prim⟩ := primitiveBinomialDirection S h hn
  have cross (c : S →₀ ℕ) (hc : c ∈ P.support) (i j : S) : c i * u j = u i * c j := by
    have rel (q : S) : Δ p * (h q : ℝ) = Δ q * h p := linear h hh p q
    have row : (c i : ℝ)*h j = (h i : ℝ)*c j := by
      apply mul_left_cancel₀ hp
      linear_combination (c i : ℝ)*rel j - (c j : ℝ)*rel i - (h p : ℝ)*linear c hc i j
    rw [hg] at row
    simp only [Finsupp.nsmul_apply,nsmul_eq_mul,Nat.cast_mul] at row
    have e : (c i : ℝ)*u j = (u i : ℝ)*c j := by
      apply mul_left_cancel₀ (show (g:ℝ) ≠ 0 by exact_mod_cast gp.ne')
      linear_combination row
    exact_mod_cast e
  let count (a : S →₀ ℕ) := univ.gcd (fun p : S => a p)
  let U := rayMonomial S u
  let F : Polynomial K := ∑ a ∈ P.support, Polynomial.monomial (count a) (P.coeff a)
  have lifted : (Polynomial.aeval U F : MvPolynomial S K) = P := by
    conv_rhs => rw [P.as_sum]
    rw [map_sum]
    apply sum_congr rfl
    intro c hc
    have shape := bandPrimitiveMultiple S u c prim (cross c hc)
    change Polynomial.aeval (rayMonomial S u) (Polynomial.monomial (count c) (P.coeff c)) = _
    rw [Polynomial.aeval_monomial,rayMonomial,monomial_pow,one_pow]
    change C (P.coeff c) * monomial (count c • u) 1 = _
    rw [C_mul_monomial,mul_one]
    exact congrArg (fun a => monomial a (P.coeff c)) shape.symm
  have positive : 0 < F.natDegree := by
    by_contra h
    have h' : F.natDegree = 0 := by omega
    have const := F.eq_C_of_natDegree_eq_zero h'
    rw [const,Polynomial.aeval_C] at lifted
    have unit : IsUnit (C (F.coeff 0) : MvPolynomial S K) := by
      apply IsUnit.map C
      apply isUnit_iff_ne_zero.mpr
      intro zero
      rw [zero,map_zero] at lifted
      exact irr.ne_zero lifted.symm
    exact irr.not_isUnit (lifted ▸ unit)
  obtain ⟨root,isRoot⟩ := IsAlgClosed.exists_root F
    (Polynomial.natDegree_pos_iff_degree_pos.mp positive).ne'
  obtain ⟨G,eqG⟩ := Polynomial.dvd_iff_isRoot.mpr isRoot
  have product : P = (U-C root)*(Polynomial.aeval U G) := by
    rw [← lifted,eqG,map_mul,map_sub,Polynomial.aeval_X,Polynomial.aeval_C]
    rfl
  have unit : IsUnit (Polynomial.aeval U G : MvPolynomial S K) := by
    rcases irr.isUnit_or_isUnit product with left|right
    · have bounded : (U-C root).totalDegree ≤ 0 := by
        simpa using totalDegree_le_of_dvd_of_isDomain (isUnit_iff_dvd_one.mp left) one_ne_zero
      have coeff : (U-C root).coeff u = 1 := by
        simp [U,rayMonomial,coeff_sub,coeff_monomial,coeff_C,un,un.symm]
      have d := coeff_eq_zero_of_totalDegree_lt (f := U-C root) (d := u)
      have ispos : 0 < u.sum (fun _ n => n) := by
        rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
        obtain ⟨q,hq⟩ : ∃ q, u q ≠ 0 := by
          by_contra no
          push Not at no
          exact un (Finsupp.ext no)
        exact (Nat.pos_of_ne_zero hq).trans_le (single_le_sum (fun j _ => Nat.zero_le (u j)) (mem_univ q))
      have z := d (bounded.trans_lt ispos)
      rw [coeff] at z
      exact (one_ne_zero z).elim
    · exact right
  have unitDegree : (Polynomial.aeval U G : MvPolynomial S K).totalDegree = 0 := by
    simpa using totalDegree_le_of_dvd_of_isDomain (isUnit_iff_dvd_one.mp unit) one_ne_zero
  rw [(totalDegree_eq_zero_iff_eq_C (p := (Polynomial.aeval U G : MvPolynomial S K))).mp unitDegree] at product
  have subset : P.support ⊆ {0,u} := by
    intro c hc
    by_contra no
    have n0 : c ≠ 0 := fun e => no (by simp [e])
    have nu : c ≠ u := fun e => no (by simp [e])
    apply mem_support_iff.mp hc
    rw [product,mul_comm,coeff_C_mul,coeff_sub]
    simp [U,rayMonomial,coeff_monomial,coeff_C,n0,n0.symm,nu,nu.symm]
  calc
    _ ≤ ({0,u} : Finset (S →₀ ℕ)).card := card_le_card subset
    _ ≤ 2 := by rw [card_insert_of_notMem (by simpa using un.symm),card_singleton]

/-- All nontrivial Laurent characters in the nonbinomial quotient are
transcendental over the algebraic coefficient field. -/
theorem bandNonbinomialCharacterTranscendental (S : Alphabet) (P : MvPolynomial S K)
    (irr : Irreducible P) (regular : constantCoeff P ≠ 0) (terms : 3 ≤ P.support.card)
    {F : Type} [Field F] [Algebra K F] (x : S → Fˣ)
    (ker : RingHom.ker (aeval (fun p => (x p : F)) : MvPolynomial S K →ₐ[K] F).toRingHom =
      Ideal.span {P}) (b : S → ℤ) (nonzero : b ≠ 0) :
    Transcendental K ((∏ p : S, x p ^ b p : Fˣ) : F) := by
  classical
  let t : F := ((∏ p : S, x p ^ b p : Fˣ) : F)
  intro alg
  have deg : (minpoly K t).degree = 1 :=
    IsAlgClosed.degree_eq_one_of_irreducible K (minpoly.irreducible alg.isIntegral)
  have eval := minpoly.aeval K t
  rw [Polynomial.eq_X_add_C_of_degree_eq_one deg,(minpoly.monic alg.isIntegral).leadingCoeff,
    Polynomial.C_1,one_mul,map_add,Polynomial.aeval_X,Polynomial.aeval_C] at eval
  let k := -(minpoly K t).coeff 0
  have value : t = algebraMap K F k := by
    rw [add_eq_zero_iff_eq_neg] at eval
    simpa [k] using eval
  let a : S →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun p => (b p).toNat)
  let c : S →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun p => (-b p).toNat)
  have bc (p : S) : (a p : ℤ) - (c p : ℤ) = b p := by
    change ((b p).toNat : ℤ) - ((-b p).toNat : ℤ) = b p
    omega
  have distinct : a ≠ c := by
    intro eq
    apply nonzero
    funext p
    simpa [eq] using (bc p).symm
  let f : MvPolynomial S K →ₐ[K] F := aeval (fun p => (x p : F))
  have ratio : t = f (monomial a 1) / f (monomial c 1) := by
    simp only [t,Units.coe_prod,Units.val_zpow_eq_zpow_val,f,aeval_monomial,one_mul,map_one,
      Finsupp.prod_fintype _ _ (fun _ => pow_zero _),← prod_div_distrib]
    apply prod_congr rfl
    intro p _
    rw [← bc p,zpow_sub₀ (x p).ne_zero,zpow_natCast,zpow_natCast]
  have den : f (monomial c 1) ≠ 0 := by
    simp only [f,aeval_monomial,map_one,one_mul]
    exact Finsupp.prod_ne_zero_iff.mpr (fun p _ => pow_ne_zero _ (x p).ne_zero)
  have numerator : f (monomial a 1) = algebraMap K F k * f (monomial c 1) :=
    (div_eq_iff den).mp (ratio.symm.trans value)
  have zero : f (monomial a 1 - monomial c k) = 0 := by
    rw [map_sub,← show C k*monomial c 1 = monomial c k by rw [C_mul_monomial,mul_one],
      map_mul,aeval_C,numerator,sub_self]
  have dvd : P ∣ monomial a 1 - monomial c k := by
    have inside : monomial a 1 - monomial c k ∈ RingHom.ker f.toRingHom := zero
    rwa [show RingHom.ker f.toRingHom = Ideal.span {P} from ker,Ideal.mem_span_singleton] at inside
  have le := bandIrreducibleBinomialDivisor S P irr regular a c distinct k dvd
  omega

end ArticleI.Manuscript
