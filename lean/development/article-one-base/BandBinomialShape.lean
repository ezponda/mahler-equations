import BandBinomialFinish

/-! A normalized two-term factor is a polynomial in a ray monomial. -/
namespace ArticleI.Manuscript
open Finset MvPolynomial
open scoped Classical

theorem normalizedBinomialRayShape (S : Alphabet) (P : MvPolynomial S K)
    (norm : constantCoeff P = 1) (two : P.support.card = 2) :
    ∃ (u : S →₀ ℕ) (d : Polynomial K), u ≠ 0 ∧ d.coeff 0 = 1 ∧
      P = Polynomial.aeval (rayMonomial S u) d := by
  classical
  have coeff0 : P.coeff 0 = 1 := by exact norm
  have zero : 0 ∈ P.support := mem_support_iff.mpr (by rw [coeff0]; exact one_ne_zero)
  have size : (P.support.erase 0).card = 1 := by rw [card_erase_of_mem zero,two]
  obtain ⟨u,erase⟩ := card_eq_one.mp size
  have ne : u ≠ 0 := (mem_erase.mp (show u ∈ P.support.erase 0 by rw [erase]; simp)).1
  have supp : P.support = insert 0 {u} := by rw [← erase,insert_erase zero]
  refine ⟨u,1+Polynomial.C (P.coeff u)*Polynomial.X,ne,by simp,?_⟩
  conv_lhs => rw [P.as_sum,supp]
  rw [sum_insert (by simpa using ne.symm),sum_singleton,coeff0]
  simp [rayMonomial,C_mul_monomial]

/-- The factor extracted from an exponent is the common gcd of its
coordinates. The resulting direction has no common integer factor. -/
theorem primitiveBinomialDirection (S : Alphabet) (a : S →₀ ℕ) (nz : a ≠ 0) :
    ∃ (g : ℕ) (u : S →₀ ℕ), 0 < g ∧ u ≠ 0 ∧ a = g • u ∧
      ∀ k : ℕ, (∀ p : S, k ∣ u p) → k = 1 := by
  classical
  let g := univ.gcd (fun p : S => a p)
  have gd (p : S) : g ∣ a p := Finset.gcd_dvd (mem_univ p)
  have existsCoord : ∃ p : S, a p ≠ 0 := by
    by_contra no
    apply nz
    push Not at no
    exact Finsupp.ext no
  obtain ⟨p,hp⟩ := existsCoord
  have gp : 0 < g := Nat.pos_of_dvd_of_pos (gd p) (Nat.pos_of_ne_zero hp)
  let u := Finsupp.mapRange (fun n : ℕ => n/g) (Nat.zero_div g) a
  have equality : a = g • u := by
    ext q
    change a q = g * u q
    exact (Nat.mul_div_cancel' (gd q)).symm
  have un : u ≠ 0 := fun z => nz (by rw [equality,z,nsmul_zero])
  refine ⟨g,u,gp,un,equality,fun k dk => ?_⟩
  have dv : g*k ∣ g := by
    apply Finset.dvd_gcd
    intro q _
    have eq := congrArg (fun b : S →₀ ℕ => b q) equality
    change a q = g*u q at eq
    rw [eq]
    exact Nat.mul_dvd_mul_left _ (dk q)
  exact Nat.dvd_one.mp (Nat.dvd_of_mul_dvd_mul_left gp (by simpa using dv : g*k ∣ g*1))

/-- The two-term factor is a univariate polynomial in a primitive
direction, with normalization of the denominator preserved. -/
theorem normalizedBinomialPrimitiveShape (S : Alphabet) (P : MvPolynomial S K)
    (norm : constantCoeff P = 1) (two : P.support.card = 2) :
    ∃ (u : S →₀ ℕ) (d : Polynomial K), u ≠ 0 ∧ d.coeff 0 = 1 ∧
      (∀ k : ℕ, (∀ p : S, k ∣ u p) → k = 1) ∧
      P = Polynomial.aeval (rayMonomial S u) d := by
  obtain ⟨a,p,ne,unit,eq⟩ := normalizedBinomialRayShape S P norm two
  obtain ⟨g,u,positive,nz,shape,prim⟩ := primitiveBinomialDirection S a ne
  refine ⟨u,Polynomial.expand K g p,nz,?_,prim,?_⟩
  · simpa [Polynomial.coeff_expand positive] using unit
  · rw [Polynomial.expand_aeval,eq,shape]
    simp only [rayMonomial,monomial_pow,one_pow]

/-- There is only one primitive integral representative of a
normalized direction with positive weight. -/
theorem primitiveBinomialDirectionUnique (S : Alphabet) (u v : S →₀ ℕ) (U V : ℝ)
    (uPos : 0 < U) (vPos : 0 < V)
    (pu : ∀ k : ℕ, (∀ p : S, k ∣ u p) → k = 1)
    (pv : ∀ k : ℕ, (∀ p : S, k ∣ v p) → k = 1)
    (same : ∀ p : S, (u p : ℝ)/U = (v p : ℝ)/V) : u = v := by
  classical
  have ug : univ.gcd (fun p : S => u p) = 1 :=
    pu _ (fun p => Finset.gcd_dvd (mem_univ p))
  have vg : univ.gcd (fun p : S => v p) = 1 :=
    pv _ (fun p => Finset.gcd_dvd (mem_univ p))
  have cross (p q : S) : u p * v q = v p * u q := by
    have product (p : S) : (u p : ℝ)*V = (v p : ℝ)*U :=
      (div_eq_div_iff uPos.ne' vPos.ne').mp (same p)
    have e : (u p : ℝ)*(v q : ℝ) = (v p : ℝ)*(u q : ℝ) := by
      apply mul_right_cancel₀ vPos.ne'
      linear_combination (v q : ℝ) * product p - (v p : ℝ) * product q
    exact_mod_cast e
  ext p
  have e : univ.gcd (fun q : S => u p * v q) = univ.gcd (fun q => v p * u q) :=
    congrArg (fun f : S → ℕ => univ.gcd f) (funext (cross p))
  simp only [Finset.gcd_mul_left,ug,vg,mul_one] at e
  exact Nat.dvd_antisymm (normalize_eq_normalize_iff.mp e).1
    (normalize_eq_normalize_iff.mp e).2

end ArticleI.Manuscript
