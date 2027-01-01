import ArticleOne.I4ContactoCoordinates
open ArticleI Finset Real MvPolynomial
open scoped Classical
namespace I4Contacto
noncomputable section
variable {F : Type*} [NormedField F] {I : Type} {S : Alphabet} {H M J d : ℕ}

variable {hs : PrimeSet S} {f : I → Series} {a : ∀ i, PrefixData S (f i)}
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
