import ArticleOne.I4BaseBlocks
noncomputable section
namespace I4Base
open ArticleI ArticleI.Manuscript MvPolynomial Finset
open scoped Classical
variable {S : Alphabet} {N : S → ℕ} {m : ℕ} {f : Series}

def weighted (r j : ℕ) : Series →ₗ[K] Series where
  toFun g := PowerSeries.mk (fun n => mix r j n * PowerSeries.coeff n g)
  map_add' g h := by ext n; simp [mul_add]
  map_smul' c g := by ext n; simp [mul_left_comm]

theorem weighted_zero (j : ℕ) (g : Series) : weighted 0 j g = euler j g := by
  ext n
  simp [weighted,mix,falling,coeffEuler,eulerLet]

theorem weighted_next (r j : ℕ) (g : Series) :
    weighted (r+1) j g = weighted r j g +
      if r < j then (-(r:K)) • weighted r (j-1) g else 0 := by
  ext n
  by_cases h : r < j
  · simp [weighted,h,step r j n h,add_mul,mul_assoc]
  · simp [weighted,h,mix,min_eq_right (by omega : j ≤ r+1),min_eq_right (le_of_not_gt h),
      Nat.sub_eq_zero_of_le (le_of_not_gt h),Nat.sub_eq_zero_of_le (by omega : j ≤ r+1)]

def rimW (N : S → ℕ) (f : Series) (r : ℕ) (i : Rim N × Fin m) :=
  weighted r i.2.val (shifts N f i.1.val)

theorem rimStep (r : ℕ) (i : Rim N × Fin m) :
    rimW N f (r+1) i = rimW N f r i +
      if r < i.2.val then (-(r:K)) • rimW N f r (predJet i) else 0 := by
  unfold rimW
  rw [weighted_next]
  rfl

theorem rimSpan (r : ℕ) :
    Submodule.span K (Set.range (cl ∘ rimW (m := m) N f r)) ≤
    Submodule.span K (Set.range (cl ∘ rimW (m := m) N f (r+1))) := by
  let L := Submodule.span K (Set.range (cl ∘ rimW (m := m) N f (r+1)))
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  change cl (rimW N f r i) ∈ L
  generalize he : i.2.val = n
  induction n using Nat.strong_induction_on generalizing i with
  | h n ih =>
    have t : cl (rimW N f (r+1) i) ∈ L := Submodule.subset_span ⟨i,rfl⟩
    rw [rimStep,map_add] at t
    split at t
    · rename_i h
      rw [map_smul] at t
      have u := ih (i.2.val - 1) (by omega) (predJet i) rfl
      exact (L.add_mem_iff_left (L.smul_mem _ u)).mp t
    · simpa using t

theorem rimWeightedIndependent (hs : PrimeSet S) (sn : S.Nonempty)
    (hf : PascalOn (S := S) univ f) (N : S → ℕ) (m r : ℕ) :
    LinearIndependent K (cl ∘ rimW (m := m) N f r) := by
  induction r with
  | zero =>
    let s (i : Rim N × Fin m) : K := (index S i.1.val.val : K)^i.2.val
    have nz (i) : s i ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (indexPos hs _).ne')
    have li := (rimIndependent hs sn N hf m).units_smul (fun i => Units.mk0 _ (nz i))
    have eq : cl ∘ rimW (m := m) N f 0 =
        fun i => Units.mk0 _ (nz i) • (cl ∘ rimJet N f) i := by
      funext i
      change cl (weighted 0 _ _) = s i • cl (rimJet N f i)
      rw [weighted_zero,shiftScale N f (i.1.val,i.2),map_smul]
      rfl
    rw [eq]
    exact li
  | succ r ih =>
    letI : FiniteDimensional K (Submodule.span K (Set.range (cl ∘ rimW (m := m) N f (r+1)))) :=
      FiniteDimensional.span_of_finite K (Set.finite_range _)
    apply linearIndependent_iff_card_le_finrank_span.mpr
    exact (linearIndependent_iff_card_le_finrank_span.mp ih).trans
      (Submodule.finrank_mono (rimSpan r))

theorem pureLinear (hs : PrimeSet S) {g h : Series} (a : NormalizedPure S g)
    (b : NormalizedPure S h) (c : K) : NormalizedPure S (g + c • h) := by
  obtain ⟨zg,D,P,d,u⟩ := a
  obtain ⟨zh,E,Q,e,v⟩ := b
  have z : PowerSeries.constantCoeff (g + c • h) = 0 := by
    rw [map_add,zg,PowerSeries.smul_eq_C_mul,map_mul,zh,mul_zero,add_zero]
  refine ⟨z,D*E,E*P + MvPolynomial.C c * (D*Q),?_,?_⟩
  · rw [← constantCoeff_eq,map_mul,constantCoeff_eq,constantCoeff_eq]
    exact mul_ne_zero d e
  obtain ⟨L,l⟩ := opLinear hs (D*E)
  rw [← l,map_add,map_smul,l,l,opAdd,opMul hs E P (by simp),opMul hs (MvPolynomial.C c) _ (by simp),
    opC,opMul hs D Q (by simp),← u,← v,← opMul hs E D zg,← opMul hs D E zh,mul_comm E D]

theorem shiftPure (hs : PrimeSet S) (hf : PascalOn (S := S) univ f)
    (a : Grid N) (j : ℕ) : NormalizedPure S (euler j (shifts N f a)) := by
  let M := monomial a.val (1:K)
  let D := den S (weights (S := S) univ j)
  let c : K := (index S a.val : K)^j
  have e := eulerEquation hs hf j
  have h : euler j (shifts N f a) = c • applyOp S M (euler j f) := by
    rw [shifts,eulerDilate,opMonomial]
  rw [h]
  refine ⟨by rw [PowerSeries.smul_eq_C_mul,map_mul,opNormalized _ e.1,mul_zero],
    D,MvPolynomial.C c * M,by rw [← constantCoeff_eq,origin]; exact one_ne_zero,?_⟩
  obtain ⟨L,l⟩ := opLinear hs D
  rw [← l,map_smul,l,← opMul hs _ _ e.1,mul_comm,opMul hs _ _ e.1,opMul hs (MvPolynomial.C c) M (by simp),opC]
  exact congrArg (fun t => c • applyOp S M t) e.2

theorem weightedPure (hs : PrimeSet S) (hf : PascalOn (S := S) univ f)
    (a : Grid N) (j r : ℕ) : NormalizedPure S (weighted r j (shifts N f a)) := by
  induction r generalizing j with
  | zero => rw [weighted_zero]; exact shiftPure hs hf a j
  | succ r ih =>
    rw [weighted_next]
    split
    · exact pureLinear hs (ih _) (ih _) _
    · rw [add_zero]; exact ih _
end I4Base
