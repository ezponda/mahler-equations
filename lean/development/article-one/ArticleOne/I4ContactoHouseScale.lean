import ArticleOne.I4ContactoMatrices
open NumberField ArticleI Finset Real MvPolynomial
open scoped Classical
namespace I4Contacto
noncomputable section
variable {F : Type*} [NormedField F] {I : Type} {S : Alphabet} {H M J d : ℕ}

variable {hs : PrimeSet S} {f : I → Series} {a : ∀ i, PrefixData S (f i)}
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
