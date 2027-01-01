import ArticleOne.I4ContactoLoss
open ArticleI Finset Real MvPolynomial
open scoped Classical
namespace I4Contacto
noncomputable section
variable {F : Type*} [NormedField F] {I : Type} {S : Alphabet} {H M J d : ℕ}

structure CutControl (hs : PrimeSet S) {f : I → Series} (a : ∀ i, PrefixData S (f i)) where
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

variable {hs : PrimeSet S} {f : I → Series} {a : ∀ i, PrefixData S (f i)}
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
