import ArticleOne.I4ContactoEffectiveTransfer

/-!
# The transfer at scales with `log H ≤ A M`, for every `A`

Lemma 6.2 (`transfer`) is used at scales `H` with `log H ≍ M`, where the constants are part of the
fixed data. The estimates of Section 6 are proved here for `H ≤ 4 ^ (T M)`, `T` any positive
integer. The gap `G = M²` and the truncation at `H / M^{s₀}`, `s₀ = |S| + 2`, do not change. The
factor `T` enters in two places:

* the number of dilations smaller than `H` is at most `(2 T M)^{|S|}`, so the number of factors of
  the common denominator of the truncated series is at most `C T^{|S|} H / M²` (`cutCost`);
* the terms of size `O(log H)` in the budget are at most a constant times `T M`, still small
  compared with `M²` (`errorRoom`, `uniformMargin`).

The constants of the lower bound do not depend on `T`; only the threshold for `M` does.
-/

set_option autoImplicit false

namespace CandidateI.Trace.ScaleRange

noncomputable section

/-! ### The cost of the truncated series -/

section Cost
open ArticleI I4Contacto Finset Polynomial
open scoped Classical
variable {F : Type*} [NormedField F] {S : Alphabet} {f : Series} {α : K} (φ : K →+* F)

/-- The cost of one row of the truncation. -/
theorem pieceCost (hs : PrimeSet S) (a : Effective.Data S f) (j : a.L) (lt : ‖φ α‖ < 1) :
    ∃ (s : Constants) (C : ℕ), ∀ T M H : ℕ, 0 < M → H ≤ 4 ^ (T * M) →
      ∃ n : ℕ, n * M ^ 2 ≤ C * T ^ Fintype.card S * H ∧
        FractionBound s α n (Effective.piece hs a j H (M ^ (Fintype.card S + 2))) := by
  obtain ⟨s, k, u⟩ := Effective.growthRow hs a j
  obtain ⟨v, l, g⟩ := placeDilations φ lt (Effective.seedAllowed j.val)
  refine ⟨s ∪ v, 2 ^ Fintype.card S * (k + l + 1), ?_⟩
  intro T M H hm hi
  let P := inversePrefix hs H (M ^ (Fintype.card S + 2)) (a.U j)
  let U := P.support
  have mw := pow_pos hm (Fintype.card S + 2)
  have below (i) (h : i ∈ U) : index S i * M ^ (Fintype.card S + 2) < H := by
    have e := MvPolynomial.mem_support_iff.mp h
    change (inversePrefix hs H (M ^ (Fintype.card S + 2)) (a.U j)).coeff i ≠ 0 at e
    rw [prefixCoefficient hs H mw] at e
    by_contra v
    exact e (ite_eq_right v)
  have size := alphabetCount hs hi U (fun i h =>
    lt_of_le_of_lt (Nat.le_mul_of_pos_right _ mw) (below i h))
  by_cases empty : U = ∅
  · have eq : P = 0 := MvPolynomial.support_eq_empty.mp empty
    refine ⟨0, by simp, ?_⟩
    change FractionBound _ _ _ (applyOp _ P (basisSeed j.val))
    rw [eq, opZero]
    exact fractionZero
  obtain ⟨j₀, hj⟩ := nonempty_iff_ne_empty.mpr empty
  let B := H / M ^ (Fintype.card S + 2)
  have low (i) (h : i ∈ U) : index S i ≤ B := (Nat.le_div_iff_mul_le mw).mpr (below i h).le
  have one : 1 ≤ B := (indexPos hs j₀).trans_le (low j₀ hj)
  refine ⟨U.card * ((k + l) * B + 1), ?_, ?_⟩
  · calc
      U.card * ((k + l) * B + 1) * M ^ 2
          ≤ ((2 * (T * M)) ^ Fintype.card S * ((k + l) * B + B)) * M ^ 2 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul size (Nat.add_le_add_left one _))
      _ = 2 ^ Fintype.card S * (k + l + 1) * T ^ Fintype.card S *
          (B * M ^ (Fintype.card S + 2)) := by
        rw [mul_pow, mul_pow, pow_add]
        ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.div_mul_le_self H (M ^ (Fintype.card S + 2)))
  · apply fractionFinset
    intro i h
    have price := u (index S i) i (Nat.lt_two_pow_self)
    have co : P.coeff i = MvPowerSeries.coeff i (a.U j) := by
      rw [show P = _ from rfl, prefixCoefficient hs H mw, ite_eq_left (below i h)]
    rw [co, Nat.add_mul]
    exact fractionSmul (Weight.raise (weightExtend subset_union_left price)
      (Nat.mul_le_mul_left _ (low i h)))
      (fractionRaise (g _ (indexPos hs i)) subset_union_right (Nat.mul_le_mul_left _ (low i h)))

/-- The cost of the truncation: at most `C T^{|S|} H / M²` factors. -/
theorem cutCost (hs : PrimeSet S) (a : Effective.Data S f) (lt : ‖φ α‖ < 1) :
    ∃ (s : Constants) (C : ℕ), ∀ T M H : ℕ, 0 < T → 0 < M → M ^ 2 ≤ H → H ≤ 4 ^ (T * M) →
      ∃ n : ℕ, n * M ^ 2 ≤ C * T ^ Fintype.card S * H ∧
        FractionBound s α n (Effective.cut hs a H (M ^ (Fintype.card S + 2))) := by
  choose u k b using fun j => pieceCost φ hs a j lt
  refine ⟨univ.biUnion u, Fintype.card a.L * ((∑ j, k j) + 1), ?_⟩
  intro T M H pt hm low hi
  choose n e g using fun j => b j T M H hm hi
  refine ⟨(univ : Finset a.L).card * ((∑ j, n j) + 1), ?_, ?_⟩
  · have h1 : (∑ j, n j) * M ^ 2 ≤ (∑ j, k j) * T ^ Fintype.card S * H := by
      rw [sum_mul, sum_mul, sum_mul]
      exact sum_le_sum fun i _ => e i
    have h2 : M ^ 2 ≤ T ^ Fintype.card S * H :=
      low.trans (Nat.le_mul_of_pos_left _ (pow_pos pt _))
    rw [card_univ]
    calc Fintype.card a.L * ((∑ j, n j) + 1) * M ^ 2
        = Fintype.card a.L * ((∑ j, n j) * M ^ 2 + M ^ 2) := by ring
      _ ≤ Fintype.card a.L *
          ((∑ j, k j) * T ^ Fintype.card S * H + T ^ Fintype.card S * H) :=
        Nat.mul_le_mul_left _ (Nat.add_le_add h1 h2)
      _ = _ := by ring
  · unfold Effective.cut expression
    apply fractionFinset
    intro i hi'
    exact fractionRaise (g i) (subset_biUnion_of_mem u hi')
      (single_le_sum (fun _ _ => Nat.zero_le _) hi')

variable {I : Type} [Fintype I]

/-- A common denominator of the truncations of the list. -/
theorem commonAtPlace {g : I → Series} (hs : PrimeSet S) (a : ∀ i, Effective.Data S (g i))
    (lt : ‖φ α‖ < 1) :
    ∃ (s : Constants) (C : ℕ), ∀ T M H : ℕ, 0 < T → 0 < M → M ^ 2 ≤ H → H ≤ 4 ^ (T * M) →
      ∃ m : ℕ, m * M ^ 2 ≤ C * T ^ Fintype.card S * H ∧
        Nonempty (CommonFraction s α m (Effective.sectionCut hs a H M)) := by
  choose u k b using fun i => cutCost φ hs (a i) lt
  refine ⟨univ.biUnion u, ∑ i, k i, ?_⟩
  intro T M H pt hm low hi
  choose n e g' using fun i => b i T M H pt hm low hi
  refine ⟨∑ i, n i, ?_, combineFractions n fun i =>
    fractionRaise (g' i) (subset_biUnion_of_mem u (mem_univ i)) le_rfl⟩
  rw [sum_mul, sum_mul, sum_mul]
  exact sum_le_sum fun i _ => e i

/-- The number of factors times the degree `d` is at most `H` for `M` large. -/
theorem room {C T M H n d s : ℕ} (pm : 0 < M) (le : n * M ^ 2 ≤ C * T ^ s * H)
    (big : C * T ^ s * d ≤ M) : n * d ≤ H := by
  apply Nat.le_of_mul_le_mul_right _ (pow_pos pm 2)
  calc n * d * M ^ 2 = n * M ^ 2 * d := by ring
    _ ≤ C * T ^ s * H * d := Nat.mul_le_mul_right _ le
    _ = H * (C * T ^ s * d) := by ring
    _ ≤ H * M ^ 2 := Nat.mul_le_mul_left _ (by nlinarith)

end Cost

/-! ### The values of the truncated series -/

section Columns
open ArticleI I4Contacto Finset Real MvPolynomial
open scoped Classical
variable {F : Type*} [NormedField F] {I : Type} [Fintype I] {S : Alphabet}
    {f : I → Series} {α : K}

/-- The columns of the auxiliary system have integral coordinates of house at most `Z ^ H`; `Z`
does not depend on `d` or `T`. -/
theorem prepareColumns (hs : PrimeSet S) (φ : K →+* F) (lt : ‖φ α‖ < 1)
    (a : ∀ i, Effective.Data S (f i)) :
    ∃ s : Constants, ∀ (L : IntermediateField ℚ K) [NumberField L], (s : Set K) ⊆ L →
      ∃ Z : ℝ, 1 ≤ Z ∧ ∀ d T : ℕ, 0 < T → ∃ M₀, ∀ M ≥ M₀, ∀ H, M ^ 2 < H → H ≤ 4 ^ (T * M) →
      Nonempty (Cleared L (Effective.sectionCut hs a H M) α H d (Z ^ H)) := by
  obtain ⟨s, C, bd⟩ := commonAtPlace φ hs a lt
  refine ⟨insert α s, ?_⟩
  intro L inst sub
  have sm : (s : Set K) ⊆ L := fun i hi => sub (mem_insert_of_mem hi)
  obtain ⟨D, A, p, pa, w⟩ := fieldWeights _ (L := L) sub
  obtain ⟨x, xe, ix, hx⟩ := w _ _ (Weight.atom α (mem_insert_self _ _))
  rw [pow_one] at ix
  have ax : ScalarHouse L ((D : K) * α) (D * A) := by
    refine ⟨(D : L) * x, ?_, ix, ?_⟩
    · change L.val ((D : L) * x) = _
      rw [map_mul, map_natCast]
      exact congrArg _ xe
    intro σ
    rw [map_mul, map_natCast, norm_mul, Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_left (by simpa using hx σ) (by positivity)
  have pd : (1 : ℝ) ≤ D := by exact_mod_cast p
  have aa : (D : ℝ) ≤ D * A := by nlinarith
  obtain ⟨B, pb, hh⟩ := prefixHouse (α := α) (I := I) sm
  let Y := (D : ℝ) * A
  refine ⟨Y * (2 * B), one_le_mul_of_one_le_of_one_le (pd.trans aa) (by linarith), ?_⟩
  intro d T pt
  refine ⟨C * T ^ Fintype.card S * d + d + 1, ?_⟩
  intro M hm H l u
  have pm : 0 < M := by omega
  obtain ⟨m, c, ⟨r⟩⟩ := bd T M H pt pm l.le u
  have fit : m * d ≤ H := room pm c (by omega)
  have dH : d ≤ H :=
    (by omega : d ≤ M).trans ((Nat.le_self_pow two_ne_zero M).trans l.le)
  obtain ⟨q, pq, small, h⟩ := hh r
  have up : Y ^ H * (2 * B ^ m) ^ d ≤ (Y * (2 * B)) ^ H := by
    rw [mul_pow Y, mul_pow (2 : ℝ), mul_pow (2 : ℝ), ← pow_mul]
    exact mul_le_mul_of_nonneg_left (mul_le_mul
      (pow_le_pow_right₀ (by norm_num) dH)
      (pow_le_pow_right₀ pb fit) (by positivity) (by positivity)) (by unfold Y; positivity)
  refine ⟨⟨r.D, r.N, r.equation, r.regular, D ^ H * q ^ d, mul_pos (pow_pos p _) (pow_pos pq _),
    ?_, ?_⟩⟩
  · push_cast
    exact le_trans (mul_le_mul (pow_le_pow_left₀ (by positivity) aa _)
      (pow_le_pow_left₀ (by positivity)
        (small.trans (by have := one_le_pow₀ (n := m) pb; linarith)) _)
      (by positivity) (by positivity)) up
  intro E N ran cells i
  push_cast
  have ch := columnHouse (by positivity) (by positivity) (scalarNat aa) ax (scalarNat small)
    (fun k => (r.N k).eval α / r.D.eval α) h ran cells i
  intro j
  obtain ⟨z, e, iz, hz⟩ := ch j
  exact ⟨z, e, iz, fun σ => (hz σ).trans up⟩

end Columns

/-! ### The data at one scale -/

section Scale
open ArticleI I4Contacto Finset Real NumberField MvPolynomial
open scoped Classical
variable {F : Type*} [NormedField F] {I : Type} {S : Alphabet} {H M J d : ℕ}
    {hs : PrimeSet S} {f : I → Series} {a : ∀ i, Effective.Data S (f i)}
    {φ : K →+* F} {α : K} {y : I → F} {R : MvPolynomial I K}
attribute [local instance] Effective.CutControl.fin

/-- The data at one scale, without an upper bound for `H`: lattice coordinates of the auxiliary
polynomials and the numerical budget. -/
structure CutScale (φ : K →+* F) (α : K) (y : I → F) (R : MvPolynomial I K)
    (ctl : Effective.CutControl hs a) (d J H M : ℕ) where
  gap : M^2 < H
  E : List ℤ
  ran : ∀ x ∈ E, 0 ≤ x ∧ x ≤ H
  shifts : Shifts f (Effective.sectionCut hs a H M) E d (J*H) (M^2)
  v : I → K
  conv : ∀ i, Absolute φ (φ α) (f i-Effective.sectionCut hs a H M i) (y i-φ (v i))
  p : LocalCosts H (M^2)
  contract : ‖φ α‖ = exp (-p.r)
  extension : Extension φ ctl.L p.η
  degree : (Module.finrank ℚ ctl.L:ℝ) = p.e
  N : ℕ
  m : ℕ
  u : ℕ
  b : ℕ
  cells : Cells I E N d
  prices : Prices H (M^2) N m u b p.ρ
  fieldDegree : (prices.e:ℝ) = p.e
  cap : (u:ℝ) ≤ exp (p.ρ*(M^2:ℕ))
  Q : K
  denominator : exp (-(p.A*H)) ≤ ‖φ Q‖
  V : (Fin m → Fin (b+1)) → MvPolynomial I K
  inj : Function.Injective V
  coords : Boxes N m u b → Fin (prices.e*prices.D) → ℤ
  radius : ℕ
  fits : 2*radius+1 ≤ prices.width
  bound : ∀ i j, |coords i j| ≤ (radius:ℤ)
  faithful : ∀ i j, coords i = coords j →
    diffImage (cells.image Q α v) R V i = diffImage (cells.image Q α v) R V j
  cof : ∀ i, ‖eval₂Hom φ y (V i)‖ ≤ exp (p.B*H)/2
  t : ℕ
  high : J*H < 2^t
  loss : let n := d*(ctl.k+1)*t
         n*log ctl.D+(p.e-p.η)*(log (N+1:ℝ)+n*log ((ctl.D:ℝ)*ctl.B)) ≤ p.err
  k : ℝ
  pk : 0 ≤ k
  large : k ≤ p.r/2*(2+H)
  logCost : k*log (2+H) ≤ p.err
  poly : ∀ j : ℕ, M^2 < j → ∃ l : ℕ, J*H+j < 2^l ∧
    (N+1:ℝ)*((ctl.D:ℝ)*ctl.B)^(d*(ctl.k+1)*l) ≤ (2+(H:ℝ)+j)^k

/-- The arithmetic data at one scale, from the truncated series and a common denominator. -/
theorem cutArithmetic {ctl : Effective.CutControl hs a} (s : CutScale φ α y R ctl d J H M)
    (pm : 0 < M) (pre : Prefix (Effective.sectionCut hs a H M) H d) :
    ∃ w : ArithmeticScale φ α f y R d J H, w.p.rate J = s.p.rate J := by
  let := ctl.fin
  have cap (c : Fin s.N → ℤ) (h : ∀ i, |c i| ≤ (s.u:ℤ)) (i) :
      |(c i:ℝ)| ≤ exp (s.p.ρ*(M^2:ℕ)) := le_trans (by exact_mod_cast h i) s.cap
  refine ⟨⟨M^2,s.gap,s.E,s.ran,_,pre,s.shifts,s.v,s.conv,s.p,s.contract,s.N,s.m,s.u,s.b,
    s.cells,s.prices,s.fieldDegree,s.Q,s.denominator,s.V,s.inj,s.coords,s.radius,s.fits,
    s.bound,s.faithful,s.cof,?_,s.k,s.pk,s.large,s.logCost,?_⟩,rfl⟩
  · intro c h U w lw nz
    have dat := ctl.house H M pm s.cells c _ (cap c h) s.t w (lw.trans_lt s.high)
    exact Classical.choice (firstFromHouse s.extension (by simpa using s.degree)
      ctl.pos ctl.base nz dat s.loss)
  intro c h U w lw j gj
  obtain ⟨l,hl,p⟩ := s.poly j gj
  have dat := ctl.house H M pm s.cells c _ (cap c h) l (w+j) (by omega)
  exact (upperFromHouse s.extension ctl.pos ctl.base dat).trans
    (mul_le_mul_of_nonneg_right p (exp_pos _).le)

/-- The same data with a basis of cofactors and the integral coordinates of the columns. -/
structure BasisScale (φ : K →+* F) (α : K) (y : I → F) (R : MvPolynomial I K)
    (ctl : Effective.CutControl hs a) (d J H M : ℕ) where
  gap : M^2 < H
  E : List ℤ
  ran : ∀ x ∈ E, 0 ≤ x ∧ x ≤ H
  shifts : Shifts f (Effective.sectionCut hs a H M) E d (J*H) (M^2)
  v : I → K
  conv : ∀ i, Absolute φ (φ α) (f i-Effective.sectionCut hs a H M i) (y i-φ (v i))
  p : LocalCosts H (M^2)
  contract : ‖φ α‖ = exp (-p.r)
  extension : Extension φ ctl.L p.η
  degree : (Module.finrank ℚ ctl.L:ℝ) = p.e
  N : ℕ
  m : ℕ
  u : ℕ
  b : ℕ
  cells : Cells I E N d
  prices : Prices H (M^2) N m u b p.ρ
  fieldDegree : (prices.e:ℝ) = p.e
  cap : (u:ℝ) ≤ exp (p.ρ*(M^2:ℕ))
  Q : K
  denominator : exp (-(p.A*H)) ≤ ‖φ Q‖
  basis : Fin m → MvPolynomial I K
  independent : LinearIndependent ℚ basis
  T : Fin (prices.e*prices.D) → MvPolynomial I K
  U : Fin N → Fin (prices.e*prices.D) → ℤ
  V : Fin m → Fin (prices.e*prices.D) → ℤ
  column : ∀ i, cells.image Q α v (Pi.single i 1) = latticeMap T (U i)
  product : ∀ i, R * basis i = latticeMap T (V i)
  A : ℕ
  B : ℕ
  left : ∀ i j, |U i j| ≤ (A:ℤ)
  right : ∀ i j, |V i j| ≤ (B:ℤ)
  fits : 2*(N*u*A+m*b*B)+1 ≤ prices.width
  Y : ℝ
  eval : ∀ i, ‖eval₂Hom φ y (basis i)‖ ≤ Y
  budget : (m:ℝ)*(b*Y) ≤ exp (p.B*H)/2
  t : ℕ
  high : J*H < 2^t
  loss : let n := d*(ctl.k+1)*t
         n*log ctl.D+(p.e-p.η)*(log (N+1:ℝ)+n*log ((ctl.D:ℝ)*ctl.B)) ≤ p.err
  k : ℝ
  pk : 0 ≤ k
  large : k ≤ p.r/2*(2+H)
  logCost : k*log (2+H) ≤ p.err
  poly : ∀ j : ℕ, M^2 < j → ∃ l : ℕ, J*H+j < 2^l ∧
    (N+1:ℝ)*((ctl.D:ℝ)*ctl.B)^(d*(ctl.k+1)*l) ≤ (2+(H:ℝ)+j)^k

/-- The lattice data attached to a basis. -/
def BasisScale.cut {ctl : Effective.CutControl hs a} (s : BasisScale φ α y R ctl d J H M) :
    CutScale φ α y R ctl d J H M :=
  ⟨s.gap,s.E,s.ran,s.shifts,s.v,s.conv,s.p,s.contract,s.extension,s.degree,
    s.N,s.m,s.u,s.b,s.cells,s.prices,s.fieldDegree,s.cap,s.Q,s.denominator,
    latticePoly s.basis,latticeInjective s.basis s.independent,coordVec s.U s.V,
    _,s.fits,coordBound _ _ s.left s.right,by
      intro i j h
      rw [coordFaithful _ _ _ _ _ _ s.column s.product,
        coordFaithful _ _ _ _ _ _ s.column s.product,h],
    fun i => (latticeCost φ y s.basis i s.eval).trans s.budget,
    s.t,s.high,s.loss,s.k,s.pk,s.large,s.logCost,s.poly⟩

end Scale

section Budget
open ArticleI I4Contacto Finset Real NumberField MvPolynomial
open scoped Classical
variable {F : Type*} [NormedField F] {I : Type} {S : Alphabet} {H M J d : ℕ}
    {hs : PrimeSet S} {f : I → Series} {a : ∀ i, Effective.Data S (f i)}
    {φ : K →+* F} {α : K} {y : I → F} {R : MvPolynomial I K}

section Houses
variable (L : IntermediateField ℚ K) [NumberField L]
/-- The same data with bounds for houses in place of coordinates. -/
structure HouseScale (φ : K →+* F) (α : K) (y : I → F) (R : MvPolynomial I K)
    (ctl : Effective.CutControl hs a) (d J H M : ℕ) where
  gap : M^2 < H
  E : List ℤ
  ran : ∀ x ∈ E, 0 ≤ x ∧ x ≤ H
  shifts : Shifts f (Effective.sectionCut hs a H M) E d (J*H) (M^2)
  v : I → K
  conv : ∀ i, Absolute φ (φ α) (f i-Effective.sectionCut hs a H M i) (y i-φ (v i))
  p : LocalCosts H (M^2)
  contract : ‖φ α‖ = exp (-p.r)
  extension : Extension φ ctl.L p.η
  degree : (Module.finrank ℚ ctl.L:ℝ) = p.e
  N : ℕ
  m : ℕ
  u : ℕ
  b : ℕ
  cells : Cells I E N d
  prices : Prices H (M^2) N m u b p.ρ
  fieldDegree : (prices.e:ℝ) = p.e
  cap : (u:ℝ) ≤ exp (p.ρ*(M^2:ℕ))
  Q : ℕ
  pq : 0 < Q
  denominator : (Q:ℝ) ≤ exp (p.A*H)
  total : Finset (I →₀ ℕ)
  small : Finset (I →₀ ℕ)
  field : Module.finrank ℚ L = prices.e
  dim : total.card = prices.D
  subdim : small.card = prices.F
  A : ℝ
  B : ℝ
  Z : ℝ
  pa : 0 ≤ A
  pb : 0 ≤ B
  pz : 0 ≤ Z
  left : ∀ i, let P := cells.image Q α v (Pi.single i 1)
              P.support ⊆ total ∧ IntegralHouse L P A
  right : IntegralHouse L R B
  support : ∀ i : Grid L small, (R*gridTerm L small i).support ⊆ total
  conjugates : ∀ i, ∀ σ : L →ₐ[ℚ] ℂ, ‖σ (integralBasis L i)‖ ≤ Z
  fits : ∀ (eq : Fintype.card (Grid L total) = prices.e*prices.D),
    let C := Classical.choose (gridCoordinates L total eq)
    2*(N*u*⌈C*A⌉₊+m*b*⌈C*(B*Z)⌉₊)+1 ≤ prices.width
  Y : ℝ
  eval : ∀ i : Grid L small, ‖eval₂Hom φ y (gridTerm L small i)‖ ≤ Y
  budget : (m:ℝ)*(b*Y) ≤ exp (p.B*H)/2
  count : N+1 ≤ (2+H)^2
  level : 2*(J+1) ≤ H
  t : ℕ
  high : J*H < 2^t
  loss : let n := d*(ctl.k+1)*t
         n*log ctl.D+(p.e-p.η)*(log (N+1:ℝ)+n*log ((ctl.D:ℝ)*ctl.B)) ≤ p.err
  large : ((2+2*⌈(ctl.D:ℝ)*ctl.B⌉₊*(d*(ctl.k+1)):ℕ):ℝ) ≤ p.r/2*(2+H)
  logCost : ((2+2*⌈(ctl.D:ℝ)*ctl.B⌉₊*(d*(ctl.k+1)):ℕ):ℝ)*log (2+H) ≤ p.err

/-- Coordinates in an integral basis from bounds for houses. -/
theorem fromHouses {ctl : Effective.CutControl hs a} (s : HouseScale L φ α y R ctl d J H M) :
    ∃ w : BasisScale φ α y R ctl d J H M, w.p.rate J = s.p.rate J := by
  have sm : Fintype.card (Grid L s.small) = s.m := by
    rw [gridCard,s.field,s.subdim]; exact s.prices.dim.symm
  have tot : Fintype.card (Grid L s.total) = s.prices.e*s.prices.D := by
    rw [gridCard,s.field,s.dim]
  let e := (Fintype.equivFinOfCardEq sm).symm
  have bd := (Classical.choose_spec (gridCoordinates L s.total tot)).2
  choose U u h using fun i => bd _ (s.left i).1 _ s.pa (s.left i).2
  choose V v k using fun i : Fin s.m => bd _ (s.support (e i)) _ (mul_nonneg s.pb s.pz)
    (gridProduct L s.small R s.pb s.pz s.right s.conjugates (e i))
  refine ⟨⟨s.gap,s.E,s.ran,s.shifts,s.v,s.conv,s.p,s.contract,s.extension,s.degree,
    s.N,s.m,s.u,s.b,s.cells,s.prices,s.fieldDegree,s.cap,s.Q,
    denominatorFloor s.extension s.p.place s.pq s.denominator,
    gridBasis L s.small sm,gridLin L _ sm,gridBasis L s.total tot,U,V,h,k,_,_,u,v,
    s.fits tot,s.Y,fun i => s.eval (e i),s.budget,s.t,s.high,s.loss,_,by positivity,
    s.large,s.logCost,?_⟩,rfl⟩
  intro j _
  have := ctl.base
  obtain ⟨l,h1,h2⟩ := degreeLoss (B := (ctl.D:ℝ)*ctl.B)
    (mul_nonneg (by positivity) (by linarith)) s.count s.level (d*(ctl.k+1)) j
  exact ⟨l,h1,by rw [Real.rpow_natCast]; exact h2⟩

end Houses

/-- The numerical budget at one scale for a polynomial `R`, without an upper bound for `H`. -/
structure ScaleBudget [Fintype I] (L : IntermediateField ℚ K) [NumberField L] (φ : K →+* F)
    (α : K) (y : I → F) (R : MvPolynomial I K) (ctl : Effective.CutControl hs a)
    (Z : ℝ) (d J H M : ℕ) where
  gap : M^2 < H
  E : List ℤ
  ran : ∀ x ∈ E, 0 ≤ x ∧ x ≤ H
  nd : E.Nodup
  shifts : Shifts f (Effective.sectionCut hs a H M) E d (J*H) (M^2)
  p : LocalCosts H (M^2)
  contract : ‖φ α‖ = exp (-p.r)
  extension : Extension φ ctl.L p.η
  degree : (Module.finrank ℚ ctl.L:ℝ) = p.e
  u : ℕ
  b : ℕ
  r : ℕ
  deg : R.totalDegree ≤ r
  le : r ≤ d
  prices : Prices H (M^2) (E.length*dimAt I d)
    (Module.finrank ℚ L * dimAt I (d-r)) u b p.ρ
  field : Module.finrank ℚ L = prices.e
  fieldDegree : (prices.e:ℝ) = p.e
  dim : dimAt I d = prices.D
  subdim : dimAt I (d-r) = prices.F
  cap : (u:ℝ) ≤ exp (p.ρ*(M^2:ℕ))
  denominator : Z^H ≤ exp (p.A*H)
  B : ℝ
  W : ℝ
  pb : 0 ≤ B
  pw : 0 ≤ W
  right : IntegralHouse L R B
  conjugates : ∀ i, ∀ σ : L →ₐ[ℚ] ℂ, ‖σ (integralBasis L i)‖ ≤ W
  fits : ∀ eq : Fintype.card (Grid L (simplex I d)) = prices.e*prices.D,
    let C := Classical.choose (gridCoordinates L (simplex I d) eq)
    2*(E.length*dimAt I d*u*⌈C*Z^H⌉₊+Module.finrank ℚ L*dimAt I (d-r)*b*⌈C*(B*W)⌉₊)+1 ≤ prices.width
  Y : ℝ
  eval : ∀ i : Grid L (simplex I (d-r)), ‖eval₂Hom φ y (gridTerm L _ i)‖ ≤ Y
  budget : ((Module.finrank ℚ L*dimAt I (d-r):ℕ):ℝ)*(b*Y) ≤ exp (p.B*H)/2
  count : E.length*dimAt I d+1 ≤ (2+H)^2
  level : 2*(J+1) ≤ H
  t : ℕ
  high : J*H < 2^t
  loss : let n := d*(ctl.k+1)*t
         n*log ctl.D+(p.e-p.η)*(log ((E.length*dimAt I d:ℕ)+1:ℝ)+n*log ((ctl.D:ℝ)*ctl.B)) ≤ p.err
  large : ((2+2*⌈(ctl.D:ℝ)*ctl.B⌉₊*(d*(ctl.k+1)):ℕ):ℝ) ≤ p.r/2*(2+H)
  logCost : ((2+2*⌈(ctl.D:ℝ)*ctl.B⌉₊*(d*(ctl.k+1)):ℕ):ℝ)*log (2+H) ≤ p.err

variable [Fintype I] [CompleteSpace F] {L : IntermediateField ℚ K} [NumberField L]
    {ctl : Effective.CutControl hs a} {Z : ℝ}

/-- The scale data from the budget and the values of the truncated series. -/
theorem makeHouseScale (sol : ∀ i, SolutionOn S (f i)) (lt : ‖φ α‖ < 1)
    (vals : ∀ i, HasSum (placeTerm φ (φ α) (f i)) (y i)) (pm : 0 < M) (pz : 1 ≤ Z)
    (q : Cleared L (Effective.sectionCut hs a H M) α H d (Z^H))
    (s : ScaleBudget L φ α y R ctl Z d J H M) :
    ∃ b : HouseScale L φ α y R ctl d J H M, b.p.rate J = s.p.rate J := by
  let cells := allCells I d H s.E s.ran s.nd
  let v := fun k => (q.P k).eval α / q.D.eval α
  refine ⟨⟨s.gap,s.E,s.ran,s.shifts,v,Effective.cutValues hs sol lt a vals pm q,
    s.p,s.contract,s.extension,s.degree,_,_,s.u,s.b,cells,s.prices,s.fieldDegree,s.cap,
    q.Q,q.pos,q.price.trans s.denominator,simplex I d,simplex I (d-s.r),s.field,
    (simplexCard I d).trans s.dim,(simplexCard I _).trans s.subdim,Z^H,s.B,s.W,
    by positivity,s.pb,s.pw,?_,s.right,?_,s.conjugates,s.fits,s.Y,s.eval,s.budget,
    s.count,s.level,s.t,s.high,s.loss,s.large,s.logCost⟩,rfl⟩
  · intro i
    exact ⟨simplexContains _ (columnDegree cells i _ _ _),q.columns s.ran cells i⟩
  intro i
  apply simplexContains
  apply (totalDegree_mul _ _).trans
  have h := (simplexMem _ _).mp i.1.property
  have b : (gridTerm L _ i).totalDegree ≤ d-s.r := (totalDegree_monomial_le _ _).trans h
  exact (Nat.add_le_add s.deg b).trans_eq (Nat.add_sub_of_le s.le)

end Budget

/-! ### The budget at `H ≤ 4 ^ (T M)` -/

section Numeric
open ArticleI I4Contacto Finset Real
open scoped Classical

/-- The margin at large scales: `log H = O(T M)` is small compared with `M² < H`. The constant `k`
does not depend on `T`. -/
theorem uniformMargin {e D F : ℕ} {ρ c Z : ℝ}
    (margin : (e : ℝ) * (priceRate Z ρ + 2) * (1 - (F : ℝ) / D) < ρ * c) :
    ∃ k : ℝ, 1 ≤ k ∧ ∀ T : ℕ, ∃ M₀ : ℕ, ∀ M ≥ M₀, ∀ H : ℕ, M ^ 2 < H →
      ∀ h : ℝ, k * h ≤ H →
      (e : ℝ) * (priceRate Z ρ + 2) * (1 - (F : ℝ) / D) + e * (15 * ((T * M : ℕ) : ℝ) / H) +
        e * h / H < ρ * c := by
  let δ := (ρ * c - e * (priceRate Z ρ + 2) * (1 - (F : ℝ) / D)) / 3
  have p : 0 < δ := by unfold δ; linarith
  let k := 1 + e / δ
  have pk : 1 ≤ k := by unfold k; exact le_add_of_nonneg_right (by positivity)
  refine ⟨k, pk, fun T => ?_⟩
  obtain ⟨M₀, b⟩ := linearRoom (a := e * 15 * T) p
  refine ⟨M₀, ?_⟩
  intro M hm H gh h big
  have low : ((M ^ 2 : ℕ) : ℝ) < H := by exact_mod_cast gh
  have hp : (0 : ℝ) < H := by exact_mod_cast (show 0 < H by omega)
  apply heightMargin hp (Nat.cast_nonneg _) (by linarith : 0 < k) big
  have l : (e : ℝ) * (15 * ((T * M : ℕ) : ℝ) / H) ≤ δ := by
    rw [← mul_div_assoc, div_le_iff₀ hp]
    calc (e : ℝ) * (15 * ((T * M : ℕ) : ℝ)) = e * 15 * T * M := by push_cast; ring
      _ ≤ δ * ((M ^ 2 : ℕ) : ℝ) := b M hm
      _ ≤ δ * H := mul_le_mul_of_nonneg_left low.le p.le
  have v : (e : ℝ) / k ≤ δ := by
    rw [div_le_iff₀ (by linarith : 0 < k)]
    unfold k
    rw [mul_add, mul_div_cancel₀ _ p.ne']
    linarith
  unfold δ at *
  linarith

/-- The sizes of the two boxes and of the coordinates; `n₀` bounds the logarithmic terms. -/
theorem makePrices {N e D F M H n₀ : ℕ} {Z ρ c h C W : ℝ}
    (pz : 1 ≤ Z) (pr : 0 ≤ ρ) (pn : 0 < n₀) (gh : M ^ 2 < H) (ph : 0 ≤ h)
    (pc : 0 ≤ C) (pw : 0 ≤ W) (pd : 0 < D)
    (dense : c * H * D ≤ ((M ^ 2 : ℕ) : ℝ) * N)
    (margin : (e : ℝ) * (priceRate Z ρ + 2) * (1 - (F : ℝ) / D) + e * (15 * n₀ / H) +
      e * h / H < ρ * c)
    (n : (N : ℝ) ≤ exp (6 * n₀)) (m : ((e * F : ℕ) : ℝ) ≤ exp n₀)
    (l : C ≤ exp n₀) (w : W ≤ exp n₀) :
    ∃ p : I4Contacto.Prices H (M ^ 2) N (e * F) (priceU ρ M) (priceB Z ρ H) ρ,
      p.e = e ∧ p.D = D ∧ p.F = F ∧
      2 * (N * priceU ρ M * ⌈C * Z ^ H⌉₊ + e * F * priceB Z ρ H * ⌈C * (exp h * W)⌉₊) + 1 ≤
        p.width := by
  let t := (priceRate Z ρ + 2) * H
  let k := ρ * ((M ^ 2 : ℕ) : ℝ)
  have pl := log_nonneg pz
  have hp : (0 : ℝ) < H := by exact_mod_cast (show 0 < H by omega)
  have pos : 0 ≤ priceRate Z ρ := add_nonneg pl pr
  have le : k ≤ ρ * H := mul_le_mul_of_nonneg_left (by exact_mod_cast gh.le) pr
  have z : (H : ℝ) * log Z ≤ t - k := by unfold t priceRate; linarith
  have sub : k ≤ t := by nlinarith
  have zz : Z ^ H ≤ exp (t - k) := by
    conv_lhs => rw [← exp_log (by linarith : 0 < Z), ← exp_nat_mul]
    exact exp_le_exp.mpr z
  let width := 2 * (N * priceU ρ M * ⌈C * Z ^ H⌉₊ +
    e * F * priceB Z ρ H * ⌈C * (exp h * W)⌉₊) + 1
  refine ⟨⟨e, D, F, rfl, pd, c, priceRate Z ρ, h, 15 * n₀ / H, dense, margin,
    logFloor _, logFloor _, width, Nat.succ_pos _, ?_⟩, rfl, rfl, rfl, le_rfl⟩
  rw [div_mul_cancel₀ _ hp.ne']
  exact widthBudget (by exact_mod_cast pn) ph pc pw (by positivity)
    (by positivity) n m l w (Nat.floor_le (exp_pos k).le) zz sub
    (Nat.floor_le (exp_pos t).le)

variable {S : Alphabet} {I : Type} {hs : PrimeSet S} {f : I → Series}
    {a : ∀ i, Effective.Data S (f i)}

/-- The total loss of size `O(T M)` is small compared with `M²`. -/
theorem errorRoom (ctl : Effective.CutControl hs a) (d T : ℕ) (pt : 0 < T) {r ρ η e : ℝ}
    (pr : 0 < r) (pe : 0 ≤ e) (pn : 0 ≤ η) (gap : e * ρ < r / 2) :
    ∃ M₀ : ℕ, ∀ M ≥ M₀, ∀ H : ℕ, M ^ 2 < H → H ≤ 4 ^ (T * M) →
    ∃ err : ℝ, err ≤ H ∧
      2 * err + log ((1 - exp (-(r / 2)))⁻¹) + log 2 ≤ (r / 2 - e * ρ) * ((M ^ 2 : ℕ) : ℝ) ∧
      (Effective.lossPower ctl d : ℝ) ≤ r / 2 * (2 + H) ∧
      (Effective.lossPower ctl d : ℝ) * log (2 + H) ≤ err ∧
      ∀ N : ℕ, N + 1 ≤ (2 + H) ^ 2 →
        let n := d * (ctl.k + 1) * (4 * (T * M) + 1)
        n * log ctl.D + (e - η) * (log (N + 1 : ℝ) + n * log ((ctl.D : ℝ) * ctl.B)) ≤ err := by
  let k := (Effective.lossPower ctl d : ℝ)
  let A := log ctl.D
  let B := log ((ctl.D : ℝ) * ctl.B)
  let l := ((d * (ctl.k + 1) : ℕ) : ℝ)
  let c := 3 * k + l * 5 * A + e * (6 + l * 5 * B)
  let q := log ((1 - exp (-(r / 2)))⁻¹) + log 2
  have p := ctl.pos
  have b := ctl.base
  have pa : 0 ≤ A := log_nonneg (by exact_mod_cast p)
  have pb : 0 ≤ B :=
    log_nonneg (one_le_mul_of_one_le_of_one_le (by exact_mod_cast p) (by linarith))
  have pl : 0 ≤ l := by unfold l; positivity
  have pk : 0 ≤ k := by unfold k; positivity
  obtain ⟨i, hi⟩ := linearRoom (a := c * T) (by norm_num : (0 : ℝ) < 1)
  obtain ⟨j, hj⟩ := linearRoom (a := 2 * (c * T) + |q|) (sub_pos.mpr gap)
  obtain ⟨t, ht⟩ := linearRoom (a := k) (by linarith : 0 < r / 2)
  refine ⟨i + j + t + 1, ?_⟩
  intro M hm H gh hi'
  have pm : (1 : ℝ) ≤ M := by exact_mod_cast (show 1 ≤ M by omega)
  have pT : 0 < T * M := Nat.mul_pos pt (by omega)
  have pT' : (1 : ℝ) ≤ ((T * M : ℕ) : ℝ) := by exact_mod_cast pT
  have cT : c * ((T * M : ℕ) : ℝ) = c * T * M := by push_cast; ring
  have lt : ((M ^ 2 : ℕ) : ℝ) < H := by exact_mod_cast gh
  refine ⟨c * ((T * M : ℕ) : ℝ), ?_, ?_, ?_, ?_, ?_⟩
  · rw [cT]
    linarith [hi M (by omega)]
  · rw [cT]
    have w := hj M (by omega)
    have g : q ≤ |q| * M := (le_abs_self q).trans (le_mul_of_one_le_right (abs_nonneg _) pm)
    unfold q at *
    linarith
  · change k ≤ _
    nlinarith [ht M (by omega)]
  · change k * _ ≤ _
    apply (mul_le_mul_of_nonneg_left (logScale pT hi') pk).trans
    rw [← mul_assoc, mul_comm k]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    unfold c
    exact (le_add_of_nonneg_right (by positivity : 0 ≤ l * 5 * A)).trans
      (le_add_of_nonneg_right (by positivity))
  intro N hn n
  have top := (countScale pT hi' hn).1
  have low : 0 ≤ log (N + 1 : ℝ) := log_nonneg (by linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)])
  have le : (n : ℝ) ≤ l * 5 * ((T * M : ℕ) : ℝ) := by
    unfold n
    rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_mul (4 : ℕ)]
    change l * ((4 : ℝ) * ((T * M : ℕ) : ℝ) + 1) ≤ _
    nlinarith
  change n * A + (e - η) * (log (N + 1 : ℝ) + n * B) ≤ _
  have u := mul_le_mul_of_nonneg_right le pa
  have v := mul_le_mul_of_nonneg_right le pb
  have z := mul_le_mul_of_nonneg_left (add_le_add top v) pe
  have g : 0 ≤ η * (log (N + 1 : ℝ) + n * B) := by positivity
  unfold c
  linarith [show 0 ≤ k * ((T * M : ℕ) : ℝ) by positivity]

end Numeric

/-! ### The budget and the transfer at integer scales -/

section Transfer
open ArticleI I4Contacto Finset Real NumberField MvPolynomial
open scoped Classical
variable {F : Type*} [NormedField F] {I : Type} [Fintype I] {S : Alphabet}
    {f : I → Series} {α : K} {y : I → F}

set_option maxHeartbeats 1500000 in
/-- The margin of Lemma 6.2 gives the budget at every large scale. The constants `k` and `C` do
not depend on `T`. -/
theorem scaleBudgetOfMargin {hs : PrimeSet S} {a : ∀ i, Effective.Data S (f i)} {φ : K →+* F}
    {d : ℕ} (L : IntermediateField ℚ K) [NumberField L] {u : ℕ}
    (ctl : Effective.CutControl hs a) (eq : ctl.L = L)
    {Z ρ c r η : ℝ} (pz : 1 ≤ Z) (pr : 0 ≤ ρ) (pos : 0 < r) (kind : η = 0 ∨ η = 1)
    (ext : Extension φ L η) (norm : ‖φ α‖ = exp (-r)) (y : I → F)
    (gap : (Module.finrank ℚ L : ℝ) * ρ < r / 2)
    (du : u ≤ d) (J : ℕ)
    (margin : (Module.finrank ℚ L : ℝ) * (priceRate Z ρ + 2) *
      (1 - (dimAt I (d - u) : ℝ) / dimAt I d) < ρ * c) :
    ∃ k C : ℝ, 1 ≤ k ∧ 0 ≤ C ∧ ∀ T : ℕ, 0 < T → ∃ M₁ : ℕ, ∀ M ≥ M₁, ∀ H : ℕ,
    M ^ 2 < H → H ≤ 4 ^ (T * M) →
    ∀ E : List ℤ, (∀ j ∈ E, 0 ≤ j ∧ j ≤ H) → E.Nodup →
    c * H ≤ ((M ^ 2 : ℕ) : ℝ) * E.length →
    Shifts f (Effective.sectionCut hs a H M) E d (J * H) (M ^ 2) →
    ∀ R : MvPolynomial I K, R.totalDegree ≤ u → ∀ h : ℝ, 0 ≤ h → k * h ≤ H →
    IntegralHouse L R (exp h) →
    ∃ b : ScaleBudget L φ α y R ctl Z d J H M, b.p.rate J ≤ C := by
  let e := Module.finrank ℚ L
  let D := dimAt I d
  let m := e * dimAt I (d - u)
  have gd : Fintype.card (Grid L (simplex I d)) = e * D := by rw [gridCard, simplexCard]
  let C₀ := Classical.choose (gridCoordinates L (simplex I d) gd)
  have cp := (Classical.choose_spec (gridCoordinates L (simplex I d) gd)).1
  obtain ⟨W, pw, wb⟩ := finiteUpper (univ : Finset (IB L × (L →ₐ[ℚ] ℂ)))
    (fun i => ‖i.2 (integralBasis L i.1)‖)
  obtain ⟨Y, py, yb⟩ := finiteUpper (univ : Finset (Grid L (simplex I (d - u))))
    (fun i => ‖eval₂Hom φ y (gridTerm L _ i)‖)
  obtain ⟨k, pk, slack⟩ := uniformMargin margin
  have lz := log_nonneg pz
  have l2 := log_nonneg (by norm_num : (1 : ℝ) ≤ 2)
  have pb : 0 ≤ priceRate Z ρ + 3 := by unfold priceRate; linarith
  refine ⟨k, log Z + r * J + e * ρ + 1 + log 2 + (priceRate Z ρ + 3), pk, by positivity,
    fun T pt => ?_⟩
  obtain ⟨m₁, ma⟩ := slack T
  obtain ⟨m₂, er⟩ := errorRoom ctl d T pt pos (Nat.cast_nonneg e)
    (show 0 ≤ η by rcases kind with h | h <;> simp [h]) gap
  obtain ⟨m₃, mc⟩ := eventualCap C₀
  obtain ⟨m₄, mw⟩ := eventualCap W
  obtain ⟨m₅, mm⟩ := eventualCap m
  obtain ⟨m₆, co⟩ := cofactorCost (m := m) py Z ρ
  refine ⟨m₁ + m₂ + m₃ + m₄ + m₅ + m₆ + D + 2 * (J + 1) + 1, ?_⟩
  intro M hm H gh hi E ran nd density shifts R deg h ph big house
  have pm : 0 < M := by omega
  have pT : 0 < T * M := Nat.mul_pos pt pm
  have mT : M ≤ T * M := Nat.le_mul_of_pos_left _ pt
  have mh : M ≤ H := by nlinarith
  have level : 2 * (J + 1) ≤ H := by omega
  have count : E.length * D + 1 ≤ (2 + H) ^ 2 := by
    nlinarith [Nat.mul_le_mul (centresCount E ran nd) (show D ≤ H by omega)]
  have pd : 0 < D := Nat.choose_pos (Nat.le_add_left _ _)
  have dense : c * H * D ≤ ((M ^ 2 : ℕ) : ℝ) * ((E.length * D : ℕ) : ℝ) := by
    rw [Nat.cast_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right density (Nat.cast_nonneg D)
  obtain ⟨p, pe, pD, pF, fit⟩ := makePrices pz pr pT gh ph cp pw pd dense
    (ma M (by omega) H gh h big) (countScale pT hi count).2 (mm (T * M) (by omega))
    (mc (T * M) (by omega)) (mw (T * M) (by omega))
  obtain ⟨err, small, room, large, lc, loss⟩ := er M (by omega) H gh hi
  let p₀ : LocalCosts H (M ^ 2) := ⟨r, e, ρ, η, err, log Z, priceRate Z ρ + 3, pos,
    Nat.cast_nonneg _, pr, kind, room, small, lz, pb⟩
  refine ⟨⟨gh, E, ran, nd, shifts, p₀, norm, ?_, ?_, _, _, u, deg, du, p, pe.symm, ?_, pD.symm,
    pF.symm, Nat.floor_le (exp_pos _).le, ?_, exp h, W, (exp_pos _).le, pw, house,
    fun i σ => wb (i, σ) (mem_univ _), ?_, Y, fun i => yb i (mem_univ _), co H (by omega), count,
    level, 4 * (T * M) + 1, scaleHigh level hi, loss _ count, large, lc⟩, le_rfl⟩
  · change Extension φ ctl.L η
    rw [eq]
    exact ext
  · change (Module.finrank ℚ ctl.L : ℝ) = (Module.finrank ℚ L : ℝ)
    rw [eq]
  · exact congrArg Nat.cast pe
  · change Z ^ H ≤ exp (log Z * H)
    rw [mul_comm, exp_nat_mul, exp_log (by linarith : 0 < Z)]
  · intro h'
    simp only [gridBoundEq L _ h' gd]
    exact fit

variable [CompleteSpace F]

/-- The lower bound for the value of `R` at one scale, for every `J` at which the first
coefficient is located. The threshold for `M` does not depend on `J`. -/
theorem pointTransfer (hs : PrimeSet S) (sol : ∀ i, SolutionOn S (f i)) (φ : K →+* F)
    (lt : ‖φ α‖ < 1) (vals : ∀ i, HasSum (placeTerm φ (φ α) (f i)) (y i))
    (a : ∀ i, Effective.Data S (f i)) :
    ∃ s : Constants, ∀ (L : IntermediateField ℚ K) [NumberField L], (s : Set K) ⊆ L →
    ∃ (ctl : Effective.CutControl hs a) (Z : ℝ), ctl.L = L ∧ 1 ≤ Z ∧
      ∀ d T : ℕ, 0 < T → ∃ M₀ : ℕ, ∀ J : ℕ, GapOrder f d J → ∀ M ≥ M₀, ∀ H : ℕ,
        H ≤ 4 ^ (T * M) → ∀ (R : MvPolynomial I K) (b : ScaleBudget L φ α y R ctl Z d J H M),
        R ≠ 0 → exp (-(b.p.rate J * H)) ≤ ‖eval₂Hom φ y R‖ := by
  obtain ⟨u, C, bd⟩ := commonAtPlace φ hs a lt
  obtain ⟨v, pick⟩ := Effective.chooseControl hs sol a
  obtain ⟨w, k⟩ := prepareColumns hs φ lt a
  refine ⟨insert α (u ∪ v) ∪ w, ?_⟩
  intro L inst sub
  obtain ⟨ctl, e⟩ := pick L fun _ h =>
    sub (mem_union_left _ (mem_insert_of_mem (mem_union_right _ h)))
  obtain ⟨Z, p, make⟩ := k L fun _ m => sub (mem_union_right _ m)
  refine ⟨ctl, Z, e, p, ?_⟩
  intro d T pt
  obtain ⟨m, cut⟩ := make d T pt
  refine ⟨C * T ^ Fintype.card S * d + m + 1, ?_⟩
  intro J ord M hm H top R b₀ nz
  have pm : 0 < M := by omega
  obtain ⟨q⟩ := cut M (by omega) H b₀.gap top
  obtain ⟨b, r₀⟩ := makeHouseScale sol lt vals pm p q b₀
  rw [← r₀]
  obtain ⟨n, l, ⟨r⟩⟩ := bd T M H pt pm b.gap.le top
  have fit : n * d ≤ H := room pm l (by omega)
  obtain ⟨x, e₁⟩ := fromHouses L b
  obtain ⟨z, g⟩ := cutArithmetic x.cut pm
    ⟨r.D, r.N, n, r.zero, r.degree, r.numerators, r.equation, fit⟩
  have rate : z.p.rate J = b.p.rate J := g.trans e₁
  rw [← rate]
  exact arithmeticTransfer ord nz z

/-- The scales at which the packing condition holds, with `M² < H ≤ 4 ^ (T M)` and `M ≥ M₀`. -/
def Available (hs : PrimeSet S) (a : ∀ i, Effective.Data S (f i)) (d J T M₀ : ℕ) (c : ℝ)
    (H : ℕ) : Prop :=
  ∃ M ≥ M₀, M ^ 2 < H ∧ H ≤ 4 ^ (T * M) ∧ ∃ E : List ℤ, (∀ j ∈ E, 0 ≤ j ∧ j ≤ H) ∧ E.Nodup ∧
    c * H ≤ ((M ^ 2 : ℕ) : ℝ) * E.length ∧
    Nonempty (Shifts f (Effective.sectionCut hs a H M) E d (J * H) (M ^ 2))

end Transfer

end

end CandidateI.Trace.ScaleRange
