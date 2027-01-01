import ArticleOne.I4ContactoArithmetic
open ArticleI Finset Real MvPolynomial
open scoped Classical
namespace I4Contacto
noncomputable section
variable {F : Type*} [NormedField F] {I : Type} {H G J d : ℕ}

structure ArithmeticScale (φ : K →+* F) (α : K) (f : I → Series) (y : I → F)
    (R : MvPolynomial I K) (d J H : ℕ) where
  G : ℕ
  gap : G < H
  E : List ℤ
  ran : ∀ x ∈ E, 0 ≤ x ∧ x ≤ H
  τ : I → Series
  pre : Prefix τ H d
  shifts : Shifts f τ E d (J*H) G
  v : I → K
  conv : ∀ i, Absolute φ (φ α) (f i-τ i) (y i-φ (v i))
  p : LocalCosts H G
  contract : ‖φ α‖ = exp (-p.r)
  N : ℕ
  m : ℕ
  a : ℕ
  b : ℕ
  cells : Cells I E N d
  prices : Prices H G N m a b p.ρ
  fieldDegree : (prices.e:ℝ) = p.e
  Q : K
  denominator : exp (-(p.A*H)) ≤ ‖φ Q‖
  V : (Fin m → Fin (b+1)) → MvPolynomial I K
  inj : Function.Injective V
  coords : Boxes N m a b → Fin (prices.e*prices.D) → ℤ
  radius : ℕ
  fits : 2*radius+1 ≤ prices.width
  bound : ∀ i j, |coords i j| ≤ (radius:ℤ)
  faithful : ∀ i j, coords i = coords j →
    diffImage (cells.image Q α v) R V i = diffImage (cells.image Q α v) R V j
  cof : ∀ i, ‖eval₂Hom φ y (V i)‖ ≤ exp (p.B*H)/2
  first : ∀ c : Fin N → ℤ, (∀ i, |c i| ≤ (a:ℤ)) →
    let U := aeval (formalInputs f τ) (cells.poly c)
    ∀ w ≤ J*H, PowerSeries.coeff w U ≠ 0 →
      NormData p (φ (PowerSeries.coeff w U))
  k : ℝ
  pk : 0 ≤ k
  large : k ≤ p.r/2*(2+H)
  loss : k*log (2+H) ≤ p.err
  poly : ∀ c : Fin N → ℤ, (∀ i, |c i| ≤ (a:ℤ)) →
    let U := aeval (formalInputs f τ) (cells.poly c)
    ∀ w ≤ J*H, ∀ j : ℕ, G < j →
      ‖φ (PowerSeries.coeff (w+j) U)‖ ≤ (2+(H:ℝ)+j)^k * exp (p.η*p.ρ*G)

variable {φ : K →+* F} {α : K} {f : I → Series} {y : I → F} {R : MvPolynomial I K}
def ArithmeticScale.toScale (s : ArithmeticScale φ α f y R d J H) :
    ScaleData φ α f y R d J H where
  G := s.G
  gap := s.gap
  E := s.E
  ran := s.ran
  τ := s.τ
  pre := s.pre
  shifts := s.shifts
  v := s.v
  conv := s.conv
  p := s.p
  contract := s.contract
  N := s.N
  m := s.m
  a := s.a
  b := s.b
  cells := s.cells
  prices := s.prices
  fieldDegree := s.fieldDegree
  Q := s.Q
  denominator := s.denominator
  V := s.V
  inj := s.inj
  code i j := ⟨(s.coords i j+s.radius).toNat,by
    have := abs_le.mp (s.bound i j)
    have := s.fits
    omega⟩
  sep := by
    intro i j h
    apply s.faithful
    funext l
    have e : (s.coords i l+s.radius).toNat = (s.coords j l+s.radius).toNat :=
      congrArg Fin.val (congrFun h l)
    have := abs_le.mp (s.bound i l)
    have := abs_le.mp (s.bound j l)
    omega
  cof := by
    intro i j
    rw [map_sub]
    exact (norm_sub_le _ _).trans (by linarith [s.cof i,s.cof j])
  lead := fun c h w l ne => normLead _ _ (s.first c h w l ne)
  growth := fun c h w l j g => (s.poly c h w l j g).trans (polyLoss s.pk s.large s.loss)

theorem arithmeticTransfer [CompleteSpace F] (ord : GapOrder f d J) (nz : R ≠ 0)
    (s : ArithmeticScale φ α f y R d J H) :
    exp (-(s.p.rate J*H)) ≤ ‖eval₂Hom φ y R‖ := oneScale ord nz s.toScale
