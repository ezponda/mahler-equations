import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Order.Filter.Finite
import Mathlib.RingTheory.MvPowerSeries.Basic

namespace I4Descenso.RationalBands
open Real Filter Finset MvPowerSeries
open scoped Classical
noncomputable section

variable {σ J : Type*}

structure Index (σ : Type*) where
  size : (σ →₀ ℕ) → ℕ
  one : size 0 = 1
  positive : ∀ a, 0 < size a
  add : ∀ a b, size (a+b) = size a * size b
  injective : Function.Injective size

def Index.weight (q : Index σ) (a : σ →₀ ℕ) := log (q.size a)

theorem Index.strict (q : Index σ) {a : σ →₀ ℕ} (h : a ≠ 0) : 1 < q.size a := by
  have ne : q.size a ≠ 1 := fun e => h (q.injective (e.trans q.one.symm))
  have pos := q.positive a
  omega

theorem Index.weight_add (q : Index σ) (a b : σ →₀ ℕ) :
    q.weight (a+b) = q.weight a + q.weight b := by
  unfold Index.weight
  rw [q.add,Nat.cast_mul,log_mul]
  all_goals exact Nat.cast_ne_zero.mpr (q.positive _).ne'

theorem Index.sublevel (q : Index σ) (T : ℝ) :
    Set.Finite {a | q.weight a < T} := by
  apply Set.Finite.of_finite_image (f := q.size) _ q.injective.injOn
  apply (Set.finite_lt_nat (⌊exp T⌋₊+1)).subset
  rintro n ⟨a,ha,rfl⟩
  have h := (exp_le_exp.mpr ha.le)
  rw [Index.weight,exp_log (by exact_mod_cast q.positive a)] at h
  exact Nat.lt_succ_of_le (Nat.le_floor h)

theorem polynomialOfTail (q : Index σ) (F : MvPowerSeries σ ℚ) (T : ℝ)
    (tail : ∀ a, T ≤ q.weight a → coeff a F = 0) :
    ∃ P : MvPolynomial σ ℚ, (P : MvPowerSeries σ ℚ) = F := by
  let s := (q.sublevel T).toFinset
  refine ⟨∑ a ∈ s, MvPolynomial.monomial a (coeff a F),?_⟩
  ext a
  simp only [MvPolynomial.coeff_coe,MvPolynomial.coeff_sum,
    MvPolynomial.coeff_monomial,Finset.sum_ite_eq']
  by_cases mem : a ∈ s
  · simp [mem]
  have lt : ¬ q.weight a < T := by simpa [s] using mem
  simp [mem,tail a (le_of_not_gt lt)]

theorem tail (q : Index σ) (F G : MvPowerSeries σ ℚ) (T C : ℝ)
    (unit : coeff 0 G = 1)
    (width : ∀ a, coeff a G ≠ 0 → q.weight a ≤ C)
    (num : ∀ a, T ≤ q.weight a → coeff a (G*F) = 0)
    (band : ∀ a, T ≤ q.weight a → q.weight a ≤ T+C → coeff a F = 0) :
    ∀ a, T ≤ q.weight a → coeff a F = 0 := by
  have go (n : ℕ) : ∀ a, q.size a = n → T ≤ q.weight a → coeff a F = 0 := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro a na lo
      by_cases hi : q.weight a ≤ T+C
      · exact band a lo hi
      have z := num a lo
      rw [coeff_mul,Finset.sum_eq_single_of_mem (0,a) (by simp),unit,one_mul] at z
      · exact z
      intro ab mem ne
      have eq := Finset.mem_antidiagonal.mp mem
      have nz : ab.1 ≠ 0 := by
        intro h
        apply ne
        exact Prod.ext h (by simpa [h] using eq)
      by_cases zero : coeff ab.1 G = 0
      · simp [zero]
      have smaller : q.size ab.2 < n := by
        rw [← na,← eq,q.add]
        simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right (q.strict nz) (q.positive ab.2)
      have bound := width _ zero
      have sum := q.weight_add ab.1 ab.2
      rw [eq] at sum
      rw [ih _ smaller _ rfl (by linarith),mul_zero]
  intro a
  exact go _ a rfl
variable [Fintype J]

def rows (F : J → MvPowerSeries σ ℚ) (a : σ →₀ ℕ) : J → ℚ :=
  fun i => coeff a (F i)

def linearCombination (F : J → MvPowerSeries σ ℚ) (u : J → ℚ) :=
  ∑ i, u i • F i

def IndependentModuloPolynomials (F : J → MvPowerSeries σ ℚ) : Prop :=
  ∀ u : J → ℚ, u ≠ 0 → ∀ P : MvPolynomial σ ℚ,
    (P : MvPowerSeries σ ℚ) ≠ linearCombination F u

theorem rowRank (q : Index σ) (F : J → MvPowerSeries σ ℚ)
    (independent : IndependentModuloPolynomials F)
    (G : MvPolynomial σ ℚ) (N : J → MvPolynomial σ ℚ)
    (unit : G.coeff 0 = 1)
    (numerator : ∀ i, (G : MvPowerSeries σ ℚ)*F i = N i) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop,
      Submodule.span ℚ (rows F '' {a | T ≤ q.weight a ∧ q.weight a ≤ T+C}) = ⊤ := by
  let C := 1 + ∑ a ∈ G.support, |q.weight a|
  let s := univ.biUnion (fun i => (N i).support)
  let L := 1 + ∑ a ∈ s, |q.weight a|
  have cp : 0 < C := by
    unfold C
    have := sum_nonneg (s := G.support) (fun a _ => abs_nonneg (q.weight a))
    linarith
  refine ⟨C,cp,?_⟩
  filter_upwards [eventually_ge_atTop L] with T ht
  let W := Submodule.span ℚ (rows F '' {a | T ≤ q.weight a ∧ q.weight a ≤ T+C})
  change W = ⊤
  by_contra proper
  obtain ⟨f,nz,ann⟩ := W.exists_dual_map_eq_bot_of_lt_top (lt_top_iff_ne_top.mpr proper) inferInstance
  let u := fun i => f (Pi.single i (1:ℚ))
  have eval (x : J → ℚ) : f x = ∑ i, u i * x i := by
    calc
      _ = f (∑ i, x i • Pi.single i (1:ℚ)) := congrArg f (pi_eq_sum_univ' x)
      _ = _ := by simp only [map_sum,map_smul,smul_eq_mul,u]; simp_rw [mul_comm]
  have unz : u ≠ 0 := by
    intro z
    apply nz
    ext x
    simp [eval,z]
  let Z := linearCombination F u
  have coeffZ (a : σ →₀ ℕ) : coeff a Z = f (rows F a) := by
    rw [eval]
    simp only [Z,linearCombination,map_sum,map_smul,smul_eq_mul,rows]
  have clear (a : σ →₀ ℕ) (lo : T ≤ q.weight a) :
      coeff a ((G : MvPowerSeries σ ℚ)*Z) = 0 := by
    have nn (i : J) : (N i).coeff a = 0 := by
      apply MvPolynomial.notMem_support_iff.mp
      intro mem
      have as : a ∈ s := mem_biUnion.mpr ⟨i,mem_univ _,mem⟩
      have cap := (le_abs_self (q.weight a)).trans
        (single_le_sum (f := fun b => |q.weight b|) (fun _ _ => abs_nonneg _) as)
      unfold L at ht
      linarith
    simp only [Z,linearCombination,mul_sum,mul_smul_comm,numerator,map_sum,map_smul,
      MvPolynomial.coeff_coe,nn,smul_zero,sum_const_zero]
  have w (a : σ →₀ ℕ) (g : coeff a (G : MvPowerSeries σ ℚ) ≠ 0) : q.weight a ≤ C := by
    have mem : a ∈ G.support := MvPolynomial.mem_support_iff.mpr (by simpa only [MvPolynomial.coeff_coe] using g)
    have cap := (le_abs_self (q.weight a)).trans
      (single_le_sum (f := fun b => |q.weight b|) (fun _ _ => abs_nonneg _) mem)
    unfold C
    linarith
  have z (a : σ →₀ ℕ) (lo : T ≤ q.weight a) (hi : q.weight a ≤ T+C) : coeff a Z = 0 := by
    have mem : rows F a ∈ W := Submodule.subset_span ⟨a,⟨lo,hi⟩,rfl⟩
    have image : f (rows F a) ∈ W.map f := Submodule.mem_map_of_mem mem
    rwa [ann,Submodule.mem_bot,← coeffZ] at image
  obtain ⟨P,eq⟩ := polynomialOfTail q Z T (tail q Z _ T C
    (by simpa only [MvPolynomial.coeff_coe] using unit) w clear z)
  exact independent u unz P eq

omit [Fintype J] in
theorem rankMonotone (q : Index σ) (F : J → MvPowerSeries σ ℚ) {T U V : ℝ} (le : U ≤ V)
    (rank : Submodule.span ℚ (rows F '' {a | T ≤ q.weight a ∧ q.weight a ≤ U}) = ⊤) :
    Submodule.span ℚ (rows F '' {a | T ≤ q.weight a ∧ q.weight a ≤ V}) = ⊤ := by
  apply top_unique
  rw [← rank]
  apply Submodule.span_mono
  rintro _ ⟨a,⟨lo,hi⟩,rfl⟩
  exact ⟨a,⟨lo,hi.trans le⟩,rfl⟩

theorem commonDenominator (F : J → MvPowerSeries σ ℚ)
    (rational : ∀ i, ∃ d n : MvPolynomial σ ℚ, d.coeff 0 = 1 ∧
      (d : MvPowerSeries σ ℚ)*F i = n) :
    ∃ G : MvPolynomial σ ℚ, ∃ N : J → MvPolynomial σ ℚ, G.coeff 0 = 1 ∧
      ∀ i, (G : MvPowerSeries σ ℚ)*F i = N i := by
  choose d n unit eq using rational
  let G := ∏ i, d i
  refine ⟨G,fun i => (∏ j ∈ univ.erase i, d j)*n i,?_ ,?_⟩
  · have read (i : J) : constantCoeff (d i : MvPowerSeries σ ℚ) = 1 := by
      rw [← coeff_zero_eq_constantCoeff_apply,MvPolynomial.coeff_coe,unit i]
    have prodCoee : (G : MvPowerSeries σ ℚ) = ∏ i, (d i : MvPowerSeries σ ℚ) :=
      map_prod (MvPolynomial.coeToMvPowerSeries.ringHom (σ := σ) (R := ℚ)) _ _
    rw [← MvPolynomial.coeff_coe,coeff_zero_eq_constantCoeff_apply,prodCoee,map_prod]
    simp [read]
  intro i
  have split : G = (∏ j ∈ univ.erase i, d j)*d i := (prod_erase_mul _ _ (mem_univ i)).symm
  rw [split,MvPolynomial.coe_mul,MvPolynomial.coe_mul,mul_assoc,eq]

theorem rationalRank (q : Index σ) (F : J → MvPowerSeries σ ℚ)
    (independent : IndependentModuloPolynomials F)
    (rational : ∀ i, ∃ d n : MvPolynomial σ ℚ, d.coeff 0 = 1 ∧
      (d : MvPowerSeries σ ℚ)*F i = n) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop,
      Submodule.span ℚ (rows F '' {a | T ≤ q.weight a ∧ q.weight a ≤ T+C}) = ⊤ := by
  obtain ⟨G,N,unit,eq⟩ := commonDenominator F rational
  exact rowRank q F independent G N unit eq

theorem shortInsideLong {B : ℝ} (bp : 1 < B) (C : ℝ) :
    ∀ᶠ T : ℝ in atTop, T+C ≤ T^B := by
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop C,
    (tendsto_rpow_atTop (sub_pos.mpr bp)).eventually_ge_atTop (2:ℝ)] with T one large pow
  have h := mul_le_mul_of_nonneg_right pow (zero_le_one.trans one)
  conv at h => rhs; arg 2; rw [← rpow_one T]
  rw [← rpow_add (zero_lt_one.trans_le one),sub_add_cancel] at h
  linarith

def primeIndex (S : Finset ℕ) (prime : ∀ p ∈ S, Nat.Prime p) : Index S where
  size a := ∏ p : S, p.val ^ a p
  one := by simp
  positive a := prod_pos fun p _ => pow_pos (prime p p.property).pos _
  add a b := by simp only [Finsupp.add_apply,pow_add,prod_mul_distrib]
  injective := by
    have read (a : S →₀ ℕ) (p : S) : (∏ q : S, q.val ^ a q).factorization p.val = a p := by
      rw [Nat.factorization_prod_apply (g := fun q : S => q.val ^ a q) (fun q _ => pow_ne_zero _ (prime q q.property).ne_zero),
        sum_eq_single p]
      · simp [Nat.factorization_pow,(prime p p.property).factorization]
      · intro q _ ne
        have hv : q.val ≠ p.val := fun e => ne (Subtype.ext e)
        simp [Nat.factorization_pow,(prime q q.property).factorization,Finsupp.single_eq_of_ne hv.symm]
      · simp
    intro a b eq
    dsimp only at eq
    ext p
    rw [← read a p,← read b p,eq]

theorem primeIndex_supported (S : Finset ℕ) (prime : ∀ p ∈ S, Nat.Prime p) (a : S →₀ ℕ) :
    ((primeIndex S prime).size a).primeFactors ⊆ S := by
  intro p hp
  have pp := Nat.prime_of_mem_primeFactors hp
  have dvd := Nat.dvd_of_mem_primeFactors hp
  change p ∣ ∏ q : S, q.val ^ a q at dvd
  obtain ⟨q,_,div⟩ := (pp.prime.dvd_finsetProd_iff (fun q : S => q.val ^ a q)).mp dvd
  have eq := (Nat.prime_dvd_prime_iff_eq pp (prime q q.property)).mp (pp.dvd_of_dvd_pow div)
  exact eq ▸ q.property

omit [Fintype J] in
theorem readRank (q : Index σ) (F : J → MvPowerSeries σ ℚ) (row : ℕ → J → ℚ)
    (read : ∀ a, row (q.size a) = rows F a)
    (domain : ℕ → Prop) (covered : ∀ a, domain (q.size a))
    {T U : ℝ} (rank : Submodule.span ℚ (rows F '' {a | T ≤ q.weight a ∧ q.weight a ≤ U}) = ⊤) :
    Submodule.span ℚ (row '' {n | domain n ∧ T ≤ log n ∧ log n ≤ U}) = ⊤ := by
  apply top_unique
  rw [← rank]
  apply Submodule.span_mono
  rintro _ ⟨a,⟨lo,hi⟩,rfl⟩
  exact ⟨q.size a,⟨covered a,lo,hi⟩,read a⟩

theorem uniformWidth {Z : Type*} [Fintype Z] {J : Z → Type*} [∀ z, Fintype (J z)]
    (q : Index σ) (F : ∀ z, J z → MvPowerSeries σ ℚ)
    (independent : ∀ z, IndependentModuloPolynomials (F z))
    (rational : ∀ z i, ∃ d n : MvPolynomial σ ℚ, d.coeff 0 = 1 ∧
      (d : MvPowerSeries σ ℚ)*F z i = n) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop, ∀ z,
      Submodule.span ℚ (rows (F z) '' {a | T ≤ q.weight a ∧ q.weight a ≤ T+C}) = ⊤ := by
  choose c cp witnesses using fun z => rationalRank q (F z) (independent z) (rational z)
  let C := 1 + ∑ z, c z
  have nonneg : 0 ≤ ∑ z, c z := sum_nonneg fun z _ => (cp z).le
  refine ⟨C,by unfold C; linarith,?_⟩
  filter_upwards [eventually_all.mpr witnesses] with T ht z
  apply rankMonotone q (F z) _ (ht z)
  have bound := single_le_sum (f := c) (fun z _ => (cp z).le) (mem_univ z)
  unfold C
  linarith

theorem naturalWidth (S : Finset ℕ) (prime : ∀ p ∈ S, Nat.Prime p)
    {Z : Type*} [Fintype Z] {J : Z → Type*} [∀ z, Fintype (J z)]
    (F : ∀ z, J z → MvPowerSeries S ℚ) (row : ∀ z, ℕ → J z → ℚ)
    (read : ∀ z a, row z ((primeIndex S prime).size a) = rows (F z) a)
    (independent : ∀ z, IndependentModuloPolynomials (F z))
    (rational : ∀ z i, ∃ d n : MvPolynomial S ℚ, d.coeff 0 = 1 ∧
      (d : MvPowerSeries S ℚ)*F z i = n) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop, ∀ z,
      Submodule.span ℚ (row z '' {n | 0 < n ∧ n.primeFactors ⊆ S ∧ T ≤ log n ∧ log n ≤ T+C}) = ⊤ := by
  let q := primeIndex S prime
  obtain ⟨C,cp,rank⟩ := uniformWidth (J := J) q F independent rational
  refine ⟨C,cp,?_⟩
  filter_upwards [rank] with T ht z
  simpa only [and_assoc] using readRank (J := J z) q (F z) (row z) (read z) (fun n => 0 < n ∧ n.primeFactors ⊆ S)
    (fun a => ⟨q.positive a,primeIndex_supported S prime a⟩) (ht z)

theorem naturalLong (S : Finset ℕ) (prime : ∀ p ∈ S, Nat.Prime p)
    {Z : Type*} [Fintype Z] {J : Z → Type*} [∀ z, Fintype (J z)]
    (F : ∀ z, J z → MvPowerSeries S ℚ) (row : ∀ z, ℕ → J z → ℚ)
    (read : ∀ z a, row z ((primeIndex S prime).size a) = rows (F z) a)
    (independent : ∀ z, IndependentModuloPolynomials (F z))
    (rational : ∀ z i, ∃ d n : MvPolynomial S ℚ, d.coeff 0 = 1 ∧
      (d : MvPowerSeries S ℚ)*F z i = n) {B : ℝ} (bp : 1 < B) :
    ∀ᶠ T : ℝ in atTop, ∀ z,
      Submodule.span ℚ (row z '' {n | 0 < n ∧ n.primeFactors ⊆ S ∧ T ≤ log n ∧ log n ≤ T^B}) = ⊤ := by
  obtain ⟨C,_,rk⟩ := naturalWidth (J := J) S prime F row read independent rational
  filter_upwards [rk,shortInsideLong bp C] with T ht le z
  apply top_unique
  rw [← ht z]
  apply Submodule.span_mono
  rintro _ ⟨n,⟨pos,smooth,lo,hi⟩,rfl⟩
  exact ⟨n,⟨pos,smooth,lo,hi.trans le⟩,rfl⟩

def fromWeights (q : Index σ) (c : ℕ → J → ℚ) (i : J) : MvPowerSeries σ ℚ :=
  fun a => c (q.size a) i

omit [Fintype J] in
theorem readFromWeights (q : Index σ) (c : ℕ → J → ℚ) (a : σ →₀ ℕ) :
    c (q.size a) = rows (fromWeights q c) a := by
  funext i
  rfl

theorem normalizeDenominator {F : MvPowerSeries σ ℚ} {d n : MvPolynomial σ ℚ}
    (unit : d.coeff 0 ≠ 0) (eq : (d : MvPowerSeries σ ℚ)*F = n) :
    ∃ d' n' : MvPolynomial σ ℚ, d'.coeff 0 = 1 ∧
      (d' : MvPowerSeries σ ℚ)*F = n' := by
  let c : MvPolynomial σ ℚ := MvPolynomial.C (d.coeff 0)⁻¹
  refine ⟨c*d,c*n,?_,?_⟩
  · unfold c; rw [MvPolynomial.coeff_C_mul,inv_mul_cancel₀ unit]
  · rw [MvPolynomial.coe_mul,MvPolynomial.coe_mul,mul_assoc,eq]

section Types

variable {I U : Type*} [Fintype I]

def typeRow (kind : I → U) (c : I → ℕ → ℚ) (z : I) (n : ℕ)
    (i : {i // kind i = kind z}) := c i.val n

def representedWeights (S : Finset ℕ) (prime : ∀ p ∈ S, Nat.Prime p)
    (kind : I → U) (c : I → ℕ → ℚ) : Prop :=
  ∀ z, let F := fromWeights (primeIndex S prime) (typeRow kind c z)
       IndependentModuloPolynomials F ∧
       ∀ i, ∃ d n : MvPolynomial S ℚ, d.coeff 0 ≠ 0 ∧
         (d : MvPowerSeries S ℚ)*F i = n

theorem typedRank (S : Finset ℕ) (prime : ∀ p ∈ S, Nat.Prime p)
    (kind : I → U) (c : I → ℕ → ℚ) (data : representedWeights S prime kind c) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop, ∀ z,
      Submodule.span ℚ (typeRow kind c z ''
        {n | 0 < n ∧ n.primeFactors ⊆ S ∧ T ≤ log n ∧ log n ≤ T+C}) = ⊤ := by
  let F := fun z => fromWeights (primeIndex S prime) (typeRow kind c z)
  have rat (z : I) (i : {i // kind i = kind z}) :
      ∃ d n : MvPolynomial S ℚ, d.coeff 0 = 1 ∧ (d : MvPowerSeries S ℚ)*F z i = n := by
    obtain ⟨d,n,pos,eq⟩ := (data z).2 i
    exact normalizeDenominator pos eq
  exact naturalWidth (J := fun z => {i // kind i = kind z}) S prime F (typeRow kind c)
    (fun z => readFromWeights _ _) (fun z => (data z).1) rat

theorem typedLongRank (S : Finset ℕ) (prime : ∀ p ∈ S, Nat.Prime p)
    (kind : I → U) (c : I → ℕ → ℚ) (data : representedWeights S prime kind c)
    {B : ℝ} (bp : 1 < B) :
    ∀ᶠ T : ℝ in atTop, ∀ z,
      Submodule.span ℚ (typeRow kind c z ''
        {n | 0 < n ∧ n.primeFactors ⊆ S ∧ T ≤ log n ∧ log n ≤ T^B}) = ⊤ := by
  obtain ⟨C,_,rk⟩ := typedRank S prime kind c data
  filter_upwards [rk,shortInsideLong bp C] with T ht le z
  apply top_unique
  rw [← ht z]
  apply Submodule.span_mono
  rintro _ ⟨n,⟨pos,smooth,lo,hi⟩,rfl⟩
  exact ⟨n,⟨pos,smooth,lo,hi.trans le⟩,rfl⟩

end Types

end
end I4Descenso.RationalBands
