import ArticleOne.I4ContactoPieceCost
namespace I4Contacto.Effective

/- Adaptación de I4ContactoPrefix al corte por filas completas. -/
open ArticleI Finset Polynomial
open scoped Classical
noncomputable section
variable {F : Type*} [NormedField F] {S : Alphabet} {f : Series} {α : K}
variable (φ : K →+* F)

variable {I : Type} [Fintype I]

theorem commonAtPlace {g : I → Series} (hs : PrimeSet S) (a : ∀ i, Data S (g i))
    (lt : ‖φ α‖ < 1) :
    ∃ (s : Constants) (C : ℕ), ∀ M H : ℕ, 0 < M → M^2 ≤ H → H ≤ 4^M →
      ∃ m : ℕ, m*M^2 ≤ C*H ∧ Nonempty (CommonFraction s α m (sectionCut hs a H M)) := by
  choose u k b using fun i => cutCost φ hs (a i) lt
  refine ⟨univ.biUnion u,∑ i, k i,?_⟩
  intro M H hm low hi
  choose n e g' using fun i => b i M H hm low hi
  refine ⟨∑ i, n i,?_,combineFractions n fun i =>
    fractionRaise (g' i) (subset_biUnion_of_mem u (mem_univ i)) le_rfl⟩
  rw [Finset.sum_mul,Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => e i

end

/- Adaptación de I4ContactoCut al corte por filas completas. -/
open ArticleI Finset Real MvPolynomial
open scoped Classical
noncomputable section
variable {F : Type*} [NormedField F] {I : Type} {S : Alphabet} {H M J d : ℕ}

structure CutControl (hs : PrimeSet S) {f : I → Series} (a : ∀ i, Data S (f i)) where
  L : IntermediateField ℚ K
  fin : FiniteDimensional ℚ L
  D : ℕ
  k : ℕ
  B : ℝ
  pos : 0 < D
  base : 2 ≤ B
  house : ∀ H M : ℕ, 0 < M → ∀ {E : List ℤ} {N d : ℕ} (s : Cells I E N d)
    (c : Fin N → ℤ) (A : ℝ), (∀ i, |(c i:ℝ)| ≤ A) → ∀ t n : ℕ, n < 2^t →
    let m := d*(k+1)*t
    ∃ x : L, (x:K) = (D:K)^m * PowerSeries.coeff n
      (aeval (formalInputs f (sectionCut hs a H M)) (s.poly c)) ∧
      IsIntegral ℤ x ∧ ∀ σ : L →ₐ[ℚ] ℂ, ‖σ x‖ ≤ N*(A*((D:ℝ)*B)^m)

variable {hs : PrimeSet S} {f : I → Series} {a : ∀ i, Data S (f i)}
    {φ : K →+* F} {α : K} {y : I → F} {R : MvPolynomial I K}
attribute [local instance] CutControl.fin

structure CutScale (φ : K →+* F) (α : K) (y : I → F) (R : MvPolynomial I K)
    (ctl : CutControl hs a) (d J H M : ℕ) where
  gap : M^2 < H
  top : H ≤ 4^M
  E : List ℤ
  ran : ∀ x ∈ E, 0 ≤ x ∧ x ≤ H
  shifts : Shifts f (sectionCut hs a H M) E d (J*H) (M^2)
  v : I → K
  conv : ∀ i, Absolute φ (φ α) (f i-sectionCut hs a H M i) (y i-φ (v i))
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

theorem cutArithmetic {ctl : CutControl hs a} (s : CutScale φ α y R ctl d J H M)
    (pm : 0 < M) (pre : Prefix (sectionCut hs a H M) H d) :
    ∃ w : ArithmeticScale φ α f y R d J H, w.p.rate J = s.p.rate J := by
  letI := ctl.fin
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

end

/- Adaptación de I4ContactoBasisScale al corte por filas completas. -/
open ArticleI Finset Real MvPolynomial
open scoped Classical
noncomputable section
variable {F : Type*} [NormedField F] {I : Type} {S : Alphabet} {H M J d : ℕ}

variable {hs : PrimeSet S} {f : I → Series} {a : ∀ i, Data S (f i)}
    {φ : K →+* F} {α : K} {y : I → F} {R : MvPolynomial I K}
structure BasisScale (φ : K →+* F) (α : K) (y : I → F) (R : MvPolynomial I K)
    (ctl : CutControl hs a) (d J H M : ℕ) where
  gap : M^2 < H
  top : H ≤ 4^M
  E : List ℤ
  ran : ∀ x ∈ E, 0 ≤ x ∧ x ≤ H
  shifts : Shifts f (sectionCut hs a H M) E d (J*H) (M^2)
  v : I → K
  conv : ∀ i, Absolute φ (φ α) (f i-sectionCut hs a H M i) (y i-φ (v i))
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

def BasisScale.cut {ctl : CutControl hs a} (s : BasisScale φ α y R ctl d J H M) :
    CutScale φ α y R ctl d J H M :=
  ⟨s.gap,s.top,s.E,s.ran,s.shifts,s.v,s.conv,s.p,s.contract,s.extension,s.degree,
    s.N,s.m,s.u,s.b,s.cells,s.prices,s.fieldDegree,s.cap,s.Q,s.denominator,
    latticePoly s.basis,latticeInjective s.basis s.independent,coordVec s.U s.V,
    _,s.fits,coordBound _ _ s.left s.right,by
      intro i j h
      rw [coordFaithful _ _ _ _ _ _ s.column s.product,
        coordFaithful _ _ _ _ _ _ s.column s.product,h],
    fun i => (latticeCost φ y s.basis i s.eval).trans s.budget,
    s.t,s.high,s.loss,s.k,s.pk,s.large,s.logCost,s.poly⟩

end

/- Adaptación de I4ContactoHouseScale al corte por filas completas. -/
open NumberField ArticleI Finset Real MvPolynomial
open scoped Classical
noncomputable section
variable {F : Type*} [NormedField F] {I : Type} {S : Alphabet} {H M J d : ℕ}

variable {hs : PrimeSet S} {f : I → Series} {a : ∀ i, Data S (f i)}
    {φ : K →+* F} {α : K} {y : I → F} {R : MvPolynomial I K}
variable (L : IntermediateField ℚ K) [NumberField L]
structure HouseScale (φ : K →+* F) (α : K) (y : I → F) (R : MvPolynomial I K)
    (ctl : CutControl hs a) (d J H M : ℕ) where
  gap : M^2 < H
  top : H ≤ 4^M
  E : List ℤ
  ran : ∀ x ∈ E, 0 ≤ x ∧ x ≤ H
  shifts : Shifts f (sectionCut hs a H M) E d (J*H) (M^2)
  v : I → K
  conv : ∀ i, Absolute φ (φ α) (f i-sectionCut hs a H M i) (y i-φ (v i))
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

theorem fromHouses {ctl : CutControl hs a} (s : HouseScale L φ α y R ctl d J H M) :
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
  refine ⟨⟨s.gap,s.top,s.E,s.ran,s.shifts,s.v,s.conv,s.p,s.contract,s.extension,s.degree,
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

end

/- Adaptación de I4ContactoFixedField al corte por filas completas. -/
open ArticleI Finset Real MvPolynomial
open scoped Classical
noncomputable section
variable {I : Type} {S : Alphabet}

theorem chooseControl [Fintype I] (hs : PrimeSet S) {f : I → Series}
    (sol : ∀ i, SolutionOn S (f i)) (a : ∀ i, Data S (f i)) :
    ∃ s : Constants, ∀ L : IntermediateField ℚ K, ∀ [FiniteDimensional ℚ L],
      (s : Set K) ⊆ L → ∃ ctl : CutControl hs a, ctl.L = L := by
  obtain ⟨u,k,h⟩ := familyGrowth hs sol a
  refine ⟨u,?_⟩
  intro L fin sub
  obtain ⟨D,B,p,b,ctrl⟩ := fieldWeights u L sub
  refine ⟨⟨L,fin,D,k,B,p,b,?_⟩,rfl⟩
  intro H M pm E N d s c A ca t n hn m
  let τ := sectionCut hs a H M
  let r := fun i => PowerSeries.coeff n (aeval (formalInputs f τ)
    (candidateTerm (s.ν i) (s.j i) 1))
  have w (i) : Weight u m (r i) := by
    have q := termCost (h H _ (pow_pos pm (Fintype.card S+2)))
      (smallCell (s.ν i) (s.j i) 1 (s.mem i) (L:=0) (by decide) (s.deg i)) t n hn
    rw [zero_add] at q
    exact q
  choose z eq g using fun i => ctrl _ _ (w i)
  refine ⟨∑ i, (c i:L)*((D:L)^m*z i),?_,?_,?_⟩
  · rw [splitCell,Finset.mul_sum]
    change L.val (∑ i, (c i:L)*((D:L)^m*z i)) = _
    rw [map_sum]
    apply sum_congr rfl
    intro i _
    rw [map_mul,map_mul,map_pow,map_intCast,map_natCast]
    change (c i:K)*((D:K)^m*(z i).val) = (D:K)^m*((c i:K)*r i)
    rw [eq,mul_left_comm]
  · exact IsIntegral.sum _ fun i _ => (isIntegral_intCast (R:=ℤ) (c i)).mul (g i).1
  intro σ
  rw [map_sum]
  refine (norm_sum_le _ _).trans ?_
  have step (i) : ‖σ ((c i:L)*((D:L)^m*z i))‖ ≤ A*((D:ℝ)*B)^m := by
    rw [map_mul,map_mul,map_pow,map_natCast,map_intCast,norm_mul,norm_mul,norm_pow,
      Complex.norm_intCast,Complex.norm_natCast,mul_pow]
    exact mul_le_mul (ca i) (mul_le_mul_of_nonneg_left ((g i).2 σ) (by positivity))
      (by positivity) ((abs_nonneg _).trans (ca i))
  simpa using sum_le_sum (s:=univ) (fun i _ => step i)

end

/- Adaptación de I4ContactoFieldTransfer al corte por filas completas. -/
open ArticleI Finset Real MvPolynomial
open scoped Classical
noncomputable section
variable {F : Type*} [NormedField F] [CompleteSpace F] {I : Type} [Fintype I]
    {S : Alphabet} {f : I → Series} {α : K}

theorem fieldTransfer (hs : PrimeSet S) (sol : ∀ i, SolutionOn S (f i))
    (li : LinearIndependent K (cl ∘ f)) (φ : K →+* F) (lt : ‖φ α‖ < 1)
    (a : ∀ i, Data S (f i)) :
    ∃ s : Constants, ∀ (L : IntermediateField ℚ K) [NumberField L], (s : Set K) ⊆ L →
    ∃ ctl : CutControl hs a, ctl.L = L ∧ ∀ d : ℕ, ∃ J₀ M₀ : ℕ, ∀ J ≥ J₀,
      GapOrder f d J ∧ ∀ M ≥ M₀, ∀ (H : ℕ) (y : I → F) (R : MvPolynomial I K)
        (b : HouseScale L φ α y R ctl d J H M),
        (∃ w : ScaleData φ α f y R d J H, w.p.rate J = b.p.rate J) ∧
        (R ≠ 0 → exp (-(b.p.rate J*H)) ≤ ‖eval₂Hom φ y R‖) := by
  obtain ⟨u,C,bd⟩ := commonAtPlace φ hs a lt
  obtain ⟨v,pick⟩ := chooseControl hs sol a
  refine ⟨insert α (u ∪ v),?_⟩
  intro L inst sub
  obtain ⟨ctl,eq⟩ := pick L (fun _ h => sub (mem_insert_of_mem (mem_union_right _ h)))
  refine ⟨ctl,eq,?_⟩
  intro d
  obtain ⟨J₀,ord⟩ := actualorder hs f sol li d
  refine ⟨J₀,C*d+1,?_⟩
  intro J hj
  refine ⟨ord J hj,?_⟩
  intro M hm H y R b
  have pm : 0 < M := by omega
  obtain ⟨n,l,⟨r⟩⟩ := bd M H pm b.gap.le b.top
  have room : n*d ≤ H := by
    apply Nat.le_of_mul_le_mul_right _ (pow_pos pm 2)
    calc
      _ = n*M^2*d := by ring
      _ ≤ C*H*d := Nat.mul_le_mul_right _ l
      _ = H*(C*d) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (by nlinarith)
  obtain ⟨w,e⟩ := fromHouses L b
  obtain ⟨z,g⟩ := cutArithmetic w.cut pm ⟨r.D,r.N,n,r.zero,r.degree,r.numerators,r.equation,room⟩
  have rate : z.p.rate J = b.p.rate J := g.trans e
  refine ⟨⟨z.toScale,rate⟩,?_⟩
  intro nz
  rw [← rate]
  exact arithmeticTransfer (ord J hj) nz z

end
