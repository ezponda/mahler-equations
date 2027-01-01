import ArticleOne.I4ContactoShifts
open ArticleI Finset Real MvPolynomial
open scoped Classical
namespace I4Contacto
noncomputable section
variable {F : Type*} [NormedField F] {I : Type} {H G J d : ℕ}

structure ScaleData (φ : K →+* F) (α : K) (f : I → Series) (y : I → F)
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
  code : Boxes N m a b → Fin (prices.e*prices.D) → Fin prices.width
  sep : ∀ i j, code i = code j →
    diffImage (cells.image Q α v) R V i = diffImage (cells.image Q α v) R V j
  cof : ∀ i j, ‖eval₂Hom φ y (V i-V j)‖ ≤ exp (p.B*H)
  lead : ∀ c : Fin N → ℤ, (∀ i, |c i| ≤ (a:ℤ)) →
    let U := aeval (formalInputs f τ) (cells.poly c)
    ∀ w ≤ J*H, PowerSeries.coeff w U ≠ 0 →
      exp (-((p.e-p.η)*p.ρ*G+p.err)) ≤ ‖φ (PowerSeries.coeff w U)‖
  growth : ∀ c : Fin N → ℤ, (∀ i, |c i| ≤ (a:ℤ)) →
    let U := aeval (formalInputs f τ) (cells.poly c)
    ∀ w ≤ J*H, ∀ j : ℕ, G < j →
      ‖φ (PowerSeries.coeff (w+j) U)‖ ≤ exp (p.η*p.ρ*G+p.err+p.r/2*j)

variable [CompleteSpace F] {φ : K →+* F} {α : K} {f : I → Series} {y : I → F}
    {R : MvPolynomial I K}

theorem oneScale (ord : GapOrder f d J) (nz : R ≠ 0) (s : ScaleData φ α f y R d J H) :
    exp (-(s.p.rate J*H)) ≤ ‖eval₂Hom φ y R‖ := by
  obtain ⟨c,nc,size,i,j,eq⟩ := pricedPair s.prices (Nat.zero_le _ |>.trans_lt s.gap) s.p.rp
    s.cells s.Q α s.v R nz s.V s.inj s.code s.sep
  have off := s.cells.offer c (L := s.a) (fun k => by
    have t := abs_le.mp (size k)
    exact le_trans (show (c k).natAbs ≤ s.a by omega) (Nat.lt_two_pow_self (n:=s.a)).le)
  obtain ⟨w,room,init,lead⟩ := ord s.gap s.pre s.ran (s.cells.nonzero c nc) off
  have gap := offerGap s.shifts off room.le lead
  have ev := congrArg (eval₂Hom φ y) eq
  rw [map_mul,map_mul,eval₂Hom_C] at ev
  have series := evalSeries φ α f s.τ y s.v s.conv (s.cells.poly c)
  let U := aeval (formalInputs f s.τ) (s.cells.poly c)
  have le : w ≤ J*H := (Nat.le_add_right _ _).trans room.le
  exact atPlace s.p s.gap _ _ _ _ _ (fun n => φ (PowerSeries.coeff n U)) w room
    s.contract series.1 ev s.denominator (s.cof i j)
    (fun k h => by rw [show PowerSeries.coeff k U = 0 from init k h,map_zero])
    (fun k h l => by rw [show PowerSeries.coeff (w+k) U = 0 from gap k h l,map_zero])
    (s.lead c size w le lead) (s.growth c size w le)
