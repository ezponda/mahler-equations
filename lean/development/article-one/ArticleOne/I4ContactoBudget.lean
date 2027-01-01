import ArticleOne.I4ContactoValues
open ArticleI Finset Real NumberField MvPolynomial
open scoped Classical
namespace I4Contacto
noncomputable section
variable {F : Type*} [NormedField F] {I : Type} [Fintype I] {S : Alphabet}
    {hs : PrimeSet S} {f : I → Series} {a : ∀ i, PrefixData S (f i)}
    {φ : K →+* F} {α : K} {y : I → F} {R : MvPolynomial I K} {d J H M : ℕ}

abbrev dimAt (I : Type) [Fintype I] (d : ℕ) := (Fintype.card I+d).choose d
structure ScaleBudget (L : IntermediateField ℚ K) [NumberField L] (φ : K →+* F)
    (α : K) (y : I → F) (R : MvPolynomial I K) (ctl : CutControl hs a)
    (Z : ℝ) (d J H M : ℕ) where
  gap : M^2 < H
  top : H ≤ 4^M
  E : List ℤ
  ran : ∀ x ∈ E, 0 ≤ x ∧ x ≤ H
  nd : E.Nodup
  shifts : Shifts f (sectionCut hs a H M) E d (J*H) (M^2)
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

variable [CompleteSpace F] {L : IntermediateField ℚ K} [NumberField L]
    {ctl : CutControl hs a} {Z : ℝ}
theorem makeHouseScale (sol : ∀ i, SolutionOn S (f i)) (lt : ‖φ α‖ < 1)
    (vals : ∀ i, HasSum (placeTerm φ (φ α) (f i)) (y i)) (pm : 0 < M) (pz : 1 ≤ Z)
    (q : Cleared L (sectionCut hs a H M) α H d (Z^H))
    (s : ScaleBudget L φ α y R ctl Z d J H M) :
    ∃ b : HouseScale L φ α y R ctl d J H M, b.p.rate J = s.p.rate J := by
  let cells := allCells I d H s.E s.ran s.nd
  let v := fun k => (q.P k).eval α / q.D.eval α
  refine ⟨⟨s.gap,s.top,s.E,s.ran,s.shifts,v,cutValues hs sol lt a vals pm q,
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
