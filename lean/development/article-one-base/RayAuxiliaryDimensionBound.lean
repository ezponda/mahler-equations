import RayAuxiliaryQuotient

/-! The auxiliary polynomial quotient has a cutoff-independent
doubling bound and concrete finite monomial rank bounds. -/

namespace ArticleI.Manuscript

open MvPolynomial
open scoped BigOperators

set_option autoImplicit false

theorem rayAuxiliaryQuotientSpace_double {K Y Z : Type} [Field K] [Fintype Y] [DecidableEq Y]
    [Finite Z] (J : RayAuxiliaryIdeal K Y Z) (d H : ℕ) (hd : 0 < d) :
    Module.finrank K (rayAuxiliaryQuotientSpace J (2 * Fintype.card Y * d) H) ≤
      (2 * Fintype.card Y + 1) ^ Fintype.card Y *
        Module.finrank K (rayAuxiliaryQuotientSpace J (Fintype.card Y * d) H) := by
  classical
  let L := Y → Fin (2 * Fintype.card Y + 1)
  let S := rayAuxiliaryQuotientSpace J (Fintype.card Y * d) H
  let T := rayAuxiliaryQuotientSpace J (2 * Fintype.card Y * d) H
  let q := rayAuxiliaryQuotientMap J
  let mon (l : L) : MvPolynomial Y (MvPolynomial Z K) :=
    monomial (Finsupp.equivFunOnFinite.symm (fun j => d * (l j).val)) 1
  let f : (L → S) →ₗ[K] RayAuxiliaryRingQuotient J :=
    ∑ l : L, ((LinearMap.mulLeft K (q (mon l))).comp S.subtype).comp (LinearMap.proj l)
  have covers : T ≤ f.range := by
    rintro x ⟨P, hP, rfl⟩
    have h := (mem_rayAuxiliaryBidegreeSpace P).1 hP
    obtain ⟨Q, hQ, eq⟩ := rayTotalDegree_decompose (RayDegreeSpace Z K H) d hd P
      (mem_coeffsIn.2 fun a => (mem_restrictTotalDegree _ _ _).2 (h.2 a)) h.1
    let xQ (l : L) : S := ⟨q (Q l), ⟨Q l, (mem_rayAuxiliaryBidegreeSpace _).2
      ⟨(hQ l).1, fun a => (mem_restrictTotalDegree _ _ _).1 (mem_coeffsIn.1 (hQ l).2 a)⟩, rfl⟩⟩
    refine ⟨xQ, ?_⟩
    change f xQ = q P
    rw [show P = ∑ l, mon l * Q l from eq, map_sum]
    simp only [f, LinearMap.sum_apply, LinearMap.coe_comp, Function.comp_apply,
      LinearMap.proj_apply, Submodule.subtype_apply, xQ, LinearMap.mulLeft_apply, map_mul]
  let _ : Module.Finite K S := rayAuxiliaryQuotientSpace_finite J _ _
  let _ : Module.Finite K f.range := Module.Finite.range f
  calc
    Module.finrank K T ≤ Module.finrank K f.range := Submodule.finrank_mono covers
    _ ≤ Module.finrank K (L → S) := LinearMap.finrank_range_le f
    _ = _ := by
      rw [Module.finrank_pi_fintype]
      simp [L, S]

theorem rayAuxiliaryRationalRank_pos {K Y Z : Type} [Field K] [Fintype Y] [DecidableEq Y]
    (J : RayAuxiliaryIdeal K Y Z) (hJ : (1 : MvPolynomial Y (RayAuxiliaryField K Z)) ∉ J)
    (D : ℕ) : 0 < rayAuxiliaryRationalRank J D := by
  classical
  let _ : Finite (RayAuxiliaryExponent Y D) := rayAuxiliaryExponent_finite Y D
  let _ : Fintype (RayAuxiliaryExponent Y D) := Fintype.ofFinite _
  let a : RayAuxiliaryExponent Y D := ⟨0, by simp⟩
  let w := rayAuxiliaryMonomialMap J D
  let _ : Module.Finite (RayAuxiliaryField K Z) w.range := Module.Finite.range w
  have one : w (Pi.single a 1) = 1 := by
    change (∑ b, Pi.single a 1 b • Ideal.Quotient.mk J (monomial b.val 1)) = _
    rw [Finset.sum_eq_single a]
    · simp [a]
    · intro b _ ne
      simp [Pi.single_eq_of_ne ne]
    · simp
  change 0 < Module.finrank (RayAuxiliaryField K Z) w.range
  apply (Module.finrank_pos_iff_of_free (RayAuxiliaryField K Z) w.range).2
  refine ⟨⟨⟨1, ⟨Pi.single a 1, one⟩⟩, 0, ?_⟩⟩
  intro eq
  have eq' : (Ideal.Quotient.mk J) 1 = 0 := by
    simpa using congrArg Subtype.val eq
  exact hJ (Ideal.Quotient.eq_zero_iff_mem.1 eq')

theorem rayDegreeSpace_rank_card {K Z : Type} [Field K] [Fintype Z] [DecidableEq Z] (H : ℕ) :
    letI : Fintype (RayAuxiliaryExponent Z H) := @Fintype.ofFinite _ (rayAuxiliaryExponent_finite Z H)
    Module.finrank K (RayDegreeSpace Z K H) = Fintype.card (RayAuxiliaryExponent Z H) := by
  let _ : Finite (RayAuxiliaryExponent Z H) := rayAuxiliaryExponent_finite Z H
  let _ : Fintype (RayAuxiliaryExponent Z H) := Fintype.ofFinite _
  exact Module.finrank_eq_card_basis
    (MvPolynomial.basisRestrictSupport K {a : Z →₀ ℕ | a.sum (fun _ e => e) ≤ H})

theorem rayDegreeSpace_rank_bounds {K Z : Type} [Field K] [Fintype Z] [DecidableEq Z] (H : ℕ) :
    (H / Fintype.card Z + 1) ^ Fintype.card Z ≤ Module.finrank K (RayDegreeSpace Z K H) ∧
      Module.finrank K (RayDegreeSpace Z K H) ≤ (H + 1) ^ Fintype.card Z := by
  classical
  let _ : Finite (RayAuxiliaryExponent Z H) := rayAuxiliaryExponent_finite Z H
  let _ : Fintype (RayAuxiliaryExponent Z H) := Fintype.ofFinite _
  rw [rayDegreeSpace_rank_card]
  let small (u : Z → Fin (H / Fintype.card Z + 1)) : RayAuxiliaryExponent Z H :=
    ⟨Finsupp.equivFunOnFinite.symm (fun i => (u i).val), by
      rw [Finsupp.sum_fintype _ _ (by simp)]
      calc
        _ ≤ ∑ _ : Z, H / Fintype.card Z :=
          Finset.sum_le_sum (fun i _ => Nat.le_of_lt_succ (u i).isLt)
        _ = Fintype.card Z * (H / Fintype.card Z) := by simp
        _ ≤ H := Nat.mul_div_le _ _⟩
  let large (u : RayAuxiliaryExponent Z H) (i : Z) : Fin (H + 1) :=
    ⟨u.val i, Nat.lt_succ_of_le (by
      have degree := u.property
      rw [Finsupp.sum_fintype _ _ (by simp)] at degree
      exact (Finset.single_le_sum (f := u.val) (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)).trans degree)⟩
  constructor
  · have inj : Function.Injective small := by
      intro u v eq
      funext i
      apply Fin.ext
      exact congrFun (Finsupp.equivFunOnFinite.symm.injective (congrArg Subtype.val eq)) i
    simpa only [Fintype.card_fun, Fintype.card_fin] using Fintype.card_le_of_injective small inj
  · have inj : Function.Injective large := by
      intro u v eq
      apply Subtype.ext
      apply Finsupp.ext
      intro i
      exact congrArg Fin.val (congrFun eq i)
    simpa only [Fintype.card_fun, Fintype.card_fin] using Fintype.card_le_of_injective large inj

/-- For a fixed integer ratio between the Taylor cutoff and the
coefficient degree, choosing enough auxiliary powers gives strictly
more unknowns than equations for the actual relation ideal. -/
theorem rayAuxiliaryQuotientSpace_strict {K Y Z : Type} [Field K] [Fintype Y] [DecidableEq Y]
    [Fintype Z] [DecidableEq Z] [Nonempty Z] (J : RayAuxiliaryIdeal K Y Z)
    (hJ : (1 : MvPolynomial Y (RayAuxiliaryField K Z)) ∉ J)
    (a d : ℕ) (ha : 0 < a) (hd : 0 < d)
    (budget : (2 * Fintype.card Y + 1) ^ Fintype.card Y *
      (2 * a * Fintype.card Z) ^ Fintype.card Z < d + 1) :
    ∃ H₀ : ℕ, ∀ H : ℕ, H₀ ≤ H →
      Module.finrank K (rayAuxiliaryQuotientSpace J (2 * Fintype.card Y * d) (a * H - 1)) <
        (d + 1) * Module.finrank K (rayAuxiliaryQuotientSpace J (Fintype.card Y * d) H) := by
  let m := Fintype.card Y
  let n := Fintype.card Z
  let C := (2*m+1)^m
  let r := rayAuxiliaryRationalRank J (m*d)
  have hn : 0 < n := Fintype.card_pos
  have hr : 0 < r := rayAuxiliaryRationalRank_pos J hJ _
  obtain ⟨c, rank⟩ := rayAuxiliaryQuotientSpace_rank J (m*d)
  refine ⟨max c 1, fun H hH => ?_⟩
  let p := a*H
  let s := H/n+1
  have hp : 0 < p := Nat.mul_pos ha (lt_of_lt_of_le Nat.zero_lt_one ((le_max_right _ _).trans hH))
  have cp : c ≤ p := ((le_max_left _ _).trans hH).trans (Nat.le_mul_of_pos_left H ha)
  have size : H ≤ n*s := by
    exact (Nat.lt_mul_div_succ H hn).le
  have cutoff : p - 1 + c + 1 ≤ (2*a*n)*s := by
    calc
      _ = p + c := by omega
      _ ≤ 2*p := by omega
      _ ≤ (2*a*n)*s := by
        simpa [p, Nat.mul_assoc] using Nat.mul_le_mul_left (2*a) size
  have power : (p - 1 + c + 1)^n ≤ (2*a*n)^n * s^n := by
    rw [← mul_pow]
    exact Nat.pow_le_pow_left cutoff _
  have low := (rayDegreeSpace_rank_bounds (K := K) (Z := Z) H).1
  have high := (rayDegreeSpace_rank_bounds (K := K) (Z := Z) (p - 1 + c)).2
  have hpowers : 0 < (r * s^n) := by
    exact Nat.mul_pos hr (pow_pos (Nat.zero_lt_succ _) _)
  change Module.finrank K (rayAuxiliaryQuotientSpace J (2*m*d) (p-1)) <
    (d+1) * Module.finrank K (rayAuxiliaryQuotientSpace J (m*d) H)
  calc
    _ ≤ C * Module.finrank K (rayAuxiliaryQuotientSpace J (m*d) (p-1)) :=
      rayAuxiliaryQuotientSpace_double J d (p-1) hd
    _ ≤ C * (r * Module.finrank K (RayDegreeSpace Z K (p-1+c))) :=
      Nat.mul_le_mul_left _ (rank (p-1)).2
    _ ≤ C * (r * ((2*a*n)^n * s^n)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (high.trans power))
    _ = (C * (2*a*n)^n) * (r * s^n) := by ac_rfl
    _ < (d+1) * (r * s^n) := Nat.mul_lt_mul_of_pos_right budget hpowers
    _ ≤ (d+1) * _ := Nat.mul_le_mul_left _ ((Nat.mul_le_mul_left r low).trans (rank H).1)

end ArticleI.Manuscript
