import Core.Main117
import Core.Repair
import Core.Nodes120
import Core.Fixed146

/- M1 conditional assembly. The declarations below take explicit
   proof arguments. No pending result is registered as an axiom. -/
noncomputable section
namespace II150
open II105 II106 II107 II108
open scoped Classical
attribute [local instance] II118.psZero

abbrev TestPoly (k : Type) [Field k] (n : ℕ) := MvPolynomial (Option (Fin n)) k
abbrev A1 (C : Type) [Field C] [IsAlgClosed C] := II108.MultiplicityEstimate (E := C)

def explicitBound (q t D Δ : ℕ) :=
  let n := t+1
  let c := 8*n^2
  let L := q*Δ^n
  let k := 2*n.factorial*c^(n*(n+1))
  let B := (D*L^2*k^2)^(n^2)
  D*(n*B)^(2*n^2)

variable {l q : ℕ} [hp : Fact l.Prime]
    {K C L : Type} [Field K] [CharZero K] [Field C] [CharP C l]
    [Algebra (ZMod l) C] [NormedField L] [NormedAlgebra ℚ_[l] L]
    {I : Type} {G : I → Type} {N : I → Set (K × K)}

-- Each slot is a whole Witt column. Its integer length is site dependent.
structure Columns (l : ℕ) [Fact l.Prime] (j : K →+* L)
    [NormedAlgebra ℚ_[l] L] (G : I → Type) where
  count : ℕ
  block : Fin count → Σ i, G i
  site : Fin count → ℕ
  order : Fin count → ℕ
  vpos : Fin count → ℕ
  wpos : Fin count → ℕ
  len : Fin count → ℕ
  pos : ∀ i, 0 < site i
  raw : (Σ i, G i) → ℕ → ℕ → PowerSeries (II119.base l j)
  dim : ℕ
  index : Fin dim ≃ (Σ i, Fin (len i))

variable {j : K →+* L}
-- Hasse before dilation, with the same parameter coefficient reused at every site.
def argument (s : Columns l j G) (i : Fin s.count) :=
  let F := s.raw (s.block i) (s.vpos i) (s.wpos i)
  PowerSeries.expand (s.site i) (s.pos i).ne'
    (PowerSeries.mk fun n : ℕ => (n.choose (s.order i) : II119.base l j) * PowerSeries.coeff n F)

def lifted (s : Columns l j G) (i : Fin s.dim) :=
  let z := s.index i
  (II118.lift l (II118.expandRing _ l hp.out.ne_zero)
    (II118.seriesLift l (II119.residue l j) (fun u => (II119.ker l j u).mp)
      ZMod.pow_card) (argument s z.1)).coeff z.2.val

def reduced (C : Type) [Field C] [Algebra (ZMod l) C] (s : Columns l j G) :=
  fun i => PowerSeries.map ((algebraMap (ZMod l) C).comp (II119.residue l j)) (lifted s i)

-- One shared model of the two fields and the series embedding.
structure World (C Ω E : Type) [Field C] [Field Ω] [Field E] where
  c : C →+* Ω
  x : Ω
  σ : Ω ≃+* Ω
  inc : Ω →+* E
  ps : PowerSeries C →+* E
  inj : Function.Injective ps
  atX : ps PowerSeries.X = inc x
  atC : ∀ a, ps (PowerSeries.C a) = inc (c a)
  transcendental : ∀ P : Polynomial C, P.eval₂ c x = 0 → P = 0
  exponent : ℕ
  move : σ x = x^exponent
  fix : ∀ a, σ (c a) = c a

variable {Ω E : Type} [Field Ω] [Field E]
-- Only the K3 instances needed for U in norm.tex 688–705.
-- This includes the zero element and does not ask for a valuation on all of E.
def World.tiny (w : World C Ω E) (f : Ω) :=
  ∃ y : PowerSeries C, PowerSeries.coeff 0 y = 0 ∧ w.inc f = w.ps y

def weightAt (w : World C Ω E) (m : ℕ) (A : Polynomial ℚ) :=
  (red C A).eval₂ w.c (w.x^m)

-- local.tex 26–51, at the common model, with the three tests separated.
def Local21 (t : Data l q I G) (w : World C Ω E) : Prop :=
  w.exponent = q ∧ (∀ i m, valid l q m → weightAt w m (t.A i) ≠ 0 ∧
    weightAt w m (t.B i) ≠ 0 ∧ weightAt w m (t.D i) ≠ 0) ∧
  (∀ i m k n, valid l q m → valid l q n → ∀ f : Ω, f ≠ 0 →
    ∀ γ : C, γ ≠ 0 → ∀ r s : ℕ,
    w.σ f/f = w.c γ * (weightAt w m (t.A i)^r / weightAt w n (t.A k)^s) →
    r = s ∧ (0 < r → (i,m) = (k,n))) ∧
  ∀ i m, valid l q m →
    let a := weightAt w m (t.A i)
    let b := weightAt w m (t.B i)
    let d := weightAt w m (t.D i)
    let δ := (Polynomial.X * (red C (t.A i)).derivative).eval₂ w.c (w.x^m) / a
    (¬ ∃ u v : Ω, w.σ u-u = d/a ∧ w.σ v-a^(l-1)*v = b/a*(u-(w.σ u)^l)) ∧
    (∀ n : Fin l, ¬ ∃ f : Ω, (q : Ω)*w.σ f-f = δ + n.val) ∧
    (∀ S : Finset (G i), ∀ r : G i → C, (∃ g ∈ S, r g ≠ 0) →
      ¬ ∃ f : Ω, w.tiny f ∧ f =
        (∑ g ∈ S, w.c (r g) * weightAt w m (t.p i g) /
          (1 - (w.x^m)^(t.a i g))^(t.b i g)) + a*w.σ f + b*(w.σ f)^l)

structure MapData (C : Type) [Field C] (n : ℕ) where
  Δ : ℕ
  den : Polynomial C
  num : Fin n → TestPoly C n

def phi {n : ℕ} (w : World C Ω E) (f : MapData C n) (z : Fin n → Ω) (i : Fin n) :=
  MvPolynomial.eval₂Hom w.c (fun u => u.elim w.x z) (f.num i) / f.den.eval₂ w.c w.x

def vec {R : Type} [CommRing R] (s : Columns l j G) (z : Fin s.dim → R)
    (i : Fin s.count) : WittVector l R :=
  WittVector.mk l fun n => if h : n < s.len i then z (s.index.symm ⟨i,⟨n,h⟩⟩) else 0

-- The summation is over ghost indices, not reduced coordinates.
def ghostVar (s : Columns l j G) (i : Fin s.dim) : TestPoly K s.dim :=
  let z := s.index i
  WittVector.ghostComponent z.2.val
    (vec s (fun k => (MvPolynomial.X (some k) : TestPoly K s.dim)) z.1)

def ghostPull {m : ℕ} (s : Columns l j G) (A : Matrix (Fin m) (Fin s.dim) K) :
    TestPoly K m →ₐ[K] TestPoly K s.dim :=
  MvPolynomial.bind₁ (fun o => o.elim (MvPolynomial.X none) (fun k =>
    ∑ i, MvPolynomial.C (A k i) * ghostVar s i))

def plus {R : Type} [CommRing R] (s : Columns l j G) (z y : Fin s.dim → R) (i : Fin s.dim) :=
  let u := s.index i
  (vec s z u.1 + vec s y u.1).coeff u.2.val

def step (s : Columns l j G) (w : World C Ω E) (f : MapData C s.dim)
    (z : Fin s.dim → Ω) (i : Fin s.dim) :=
  let u := s.index i
  (vec s (phi w f (w.σ ∘ z)) u.1 - vec s (phi w f 0) u.1).coeff u.2.val

def kernels (s : Columns l j G) (w : World C Ω E) (f : MapData C s.dim) :=
  {z : Fin s.dim → Ω | ∃ r : ℕ, 0 < r ∧ (step s w f)^[r] z = 0}

def point (s : Columns l j G) (w : World C Ω E) := w.ps ∘ reduced C s
def locus (s : Columns l j G) (w : World C Ω E) :=
  {z : Fin s.dim → E | ∀ P : MvPolynomial (Fin s.dim) Ω,
    MvPolynomial.eval₂Hom w.inc (point s w) P = 0 → MvPolynomial.eval₂Hom w.inc z P = 0}
def stabilizer (s : Columns l j G) (w : World C Ω E) :=
  {k : Fin s.dim → Ω | ∀ z ∈ locus s w, plus s z (w.inc ∘ k) ∈ locus s w}
abbrev Scalar (s : Columns l j G) := {i : Fin s.dim // s.order (s.index i).1 = 0}
def scalarGeneric (s : Columns l j G) (w : World C Ω E) :=
  ∀ P : MvPolynomial (Scalar s) Ω, P ≠ 0 →
    MvPolynomial.eval₂Hom w.inc (fun i : Scalar s => point s w i.val) P ≠ 0
def dense {n : ℕ} (S : Set (Fin n → Ω)) :=
  ∀ P : MvPolynomial (Fin n) Ω, (∀ z ∈ S, MvPolynomial.eval z P = 0) → P = 0

-- The transformed test lives over K until content has been removed.
def integralY (s : Columns l j G) :=
  fun i => PowerSeries.map (II119.base l j).subtype (lifted s i)
def Primitive (s : Columns l j G) (C : Type) [Field C] [Algebra (ZMod l) C]
    (P : TestPoly K s.dim) (d : ℕ) :=
  ∃ (R : Subring K) (ρ : R →+* C) (c : K)
    (U : MvPolynomial (Option (Fin s.dim)) R) (Z : PowerSeries R),
    c ≠ 0 ∧ MvPolynomial.map R.subtype U = MvPolynomial.C c * P ∧
    MvPolynomial.map ρ U ≠ 0 ∧ (MvPolynomial.map ρ U).totalDegree ≤ d ∧
    PowerSeries.map R.subtype Z = PowerSeries.C c * germ (integralY s) P ∧
    PowerSeries.map ρ Z = germ (reduced C s) (MvPolynomial.map ρ U)

omit [CharP C l] in
theorem returnOrder {s : Columns l j G} {P : TestPoly K s.dim} {d : ℕ} {b : ℕ}
    (prim : Primitive s C P d)
    (cap : ∀ Q : TestPoly C s.dim, Q ≠ 0 → Q.totalDegree ≤ d →
      ∃ n ≤ b, PowerSeries.coeff n (germ (reduced C s) Q) ≠ 0) :
    ∃ n ≤ b, PowerSeries.coeff n (germ (integralY s) P) ≠ 0 := by
  obtain ⟨R,ρ,c,U,Z,_,_,nz,deg,liftEq,redEq⟩ := prim
  obtain ⟨n,hn,h⟩ := cap _ nz deg
  refine ⟨n,hn,fun e => h ?_⟩
  have eq := congrArg (PowerSeries.coeff n) liftEq
  rw [PowerSeries.coeff_map,PowerSeries.coeff_C_mul,e,mul_zero] at eq
  have z : PowerSeries.coeff n Z = 0 := Subtype.ext eq
  rw [← redEq,PowerSeries.coeff_map,z,map_zero]

-- The count is of distinct labels, not selected coordinates.
def cost {m : ℕ} (B : MvPolynomial (Fin 3) ℝ) (ns : Fin m → ℕ) (D M : ℕ) :=
  MvPolynomial.eval (fun i => ![((Finset.univ.image ns).card : ℝ), Real.log M, Real.log D] i) B

variable [IsAlgClosed C]
structure Batch (t : Data l q I G) (w : World C Ω E) (j : K →+* L)
    {m : ℕ} (u : Fin m → Index q G N) (Z : Fin m → PowerSeries K)
    (D M : ℕ) (B : MvPolynomial (Fin 3) ℝ) where
  cols : Columns l j G
  layout : ∀ i, valid l q (cols.site i) ∧ 0 < cols.len i ∧
    ∃ k, cols.block i = ⟨(u k).val.1.1,(u k).val.2.1⟩
  cover : ∀ k, ∃ i, cols.block i = ⟨(u k).val.1.1,(u k).val.2.1⟩ ∧
    ∃ h < cols.len i, lab (u k) = cols.site i * l^h
  children : ∀ i, 1 < cols.len i → ∀ d ∈ t.more (cols.block i).1,
    ∃ a, cols.block a = cols.block i ∧ cols.site a = d * cols.site i ∧
      cols.order a = cols.order i ∧ cols.vpos a = cols.vpos i ∧ cols.wpos a = cols.wpos i ∧
      cols.len i ≤ cols.len a + 1
  positive : 0 < cols.dim
  sys : MapData C cols.dim
  delta : 2 ≤ sys.Δ
  d : ℕ
  degree : 2 ≤ d
  -- This is a concrete map of polynomial rings, independent of the test.
  rows : Matrix (Fin m) (Fin cols.dim) K
  support : ∀ k i, rows k i ≠ 0 →
    cols.block (cols.index i).1 = ⟨(u k).val.1.1,(u k).val.2.1⟩ ∧
    lab (u k) = cols.site (cols.index i).1 * l^(cols.index i).2.val
  pull : TestPoly K m →ₐ[K] TestPoly K cols.dim
  formula : pull = ghostPull cols rows
  faithful : Function.Injective pull
  agrees : ∀ P, germ (integralY cols) (pull P) = germ Z P
  degreePull : ∀ P : TestPoly K m, P.totalDegree ≤ D → (pull P).totalDegree ≤ d
  primitive : ∀ P : TestPoly K cols.dim, P ≠ 0 → P.totalDegree ≤ d → Primitive cols C P d
  system : II108.FiniteSystem q cols.dim sys.Δ (reduced C cols) sys.den sys.num
  scalar : Local21 t w → scalarGeneric cols w
  density : Local21 t w → dense (kernels cols w sys)
  translation : scalarGeneric cols w → kernels cols w sys ⊆ stabilizer cols w
  spread : dense (stabilizer cols w) → ∀ P : TestPoly C cols.dim,
    P ≠ 0 → germ (reduced C cols) P ≠ 0
  budget : Real.log (2 + (explicitBound q cols.dim d sys.Δ : ℝ)) ≤
    cost B (lab ∘ u) D M

theorem batchContact {t : Data l q I G} {w : World C Ω E}
    {m D M : ℕ} {u : Fin m → Index q G N} {Z : Fin m → PowerSeries K}
    {B : MvPolynomial (Fin 3) ℝ} (s : Batch t w j u Z D M B)
    (localFacts : Local21 t w) (mult : A1 C) (hq : 2 ≤ q) (unitq : (q:C) ≠ 0)
    (P : TestPoly K m) (nz : P ≠ 0) (deg : P.totalDegree ≤ D) :
    finiteOrderLE (germ Z P) (cost B (lab ∘ u) D M) := by
  have stable := s.translation (s.scalar localFacts)
  have full : dense (stabilizer s.cols w) := by
    intro Q hQ
    exact s.density localFacts Q (fun z hz => hQ z (stable hz))
  have cap := mult q s.cols.dim s.d s.sys.Δ (reduced C s.cols) s.sys.den s.sys.num
    hq unitq s.positive s.degree s.delta (s.spread full) s.system
  have pn : s.pull P ≠ 0 := fun h => nz (s.faithful (h.trans (map_zero s.pull).symm))
  obtain ⟨n,hn,h⟩ := returnOrder (b := explicitBound q s.cols.dim s.d s.sys.Δ)
    (s.primitive _ pn (s.degreePull P deg)) cap
  rw [s.agrees] at h
  refine ⟨n,h,le_trans (Real.log_le_log (by positivity) ?_) s.budget⟩
  exact add_le_add le_rfl (Nat.cast_le.mpr hn)

-- A common chart for all windows, with B chosen before m,D,M and the list.
def Assembly (t : Data l q I G) (w : World C Ω E) (j : K →+* L)
    (N : I → Set (K × K)) (F : ∀ b : Block N, G b.1 → Germ K) :=
  ∀ (T : Finset (Σ b : Block N, G b.1)) (J : ℕ),
    ∃ B : MvPolynomial (Fin 3) ℝ, ∀ (m D M : ℕ) (e : Fin m ↪ Window N G q T J),
    0 < m → 2 ≤ D → (∀ i, lab (e i).val ≤ M) →
    Nonempty (Batch t w j (fun i => (e i).val) (fun i => series F (e i).val) D M B)

theorem cor312 {t : Data l q I G} {w : World C Ω E}
    {F : ∀ b : Block N, G b.1 → Germ K}
    (mult : A1 C) (localFacts : Local21 t w) (hq : 2 ≤ q) (unitq : (q:C) ≠ 0)
    (build : Assembly t w j N F) : Cor312 q N F := by
  intro T J
  obtain ⟨B,h⟩ := build T J
  refine ⟨B,?_⟩
  intro m D M e hm hD hM P nz deg
  obtain ⟨s⟩ := h m D M e hm hD hM
  exact batchContact s localFacts mult hq unitq P nz deg

variable [Algebra K ℂ] [Algebra.IsAlgebraic ℚ K] [IsAlgClosed K]
    [Algebra.IsAlgebraic (ZMod l) C] [IsAlgClosure ℚ_[l] L] [∀ i, Nonempty (G i)]
theorem main150 (t : Data l q I G) (w : World C Ω E) (N : I → Set (K × K))
    (j : K →+* L) (α : K) (mult : A1 C)
    (prop21 : 2 ≤ q → Nat.Coprime q l → tests C t → Local21 t w)
    (assemble : 2 ≤ q → Nat.Coprime q l → tests C t →
      (∀ i, ∀ x ∈ N i, ‖j x.1‖ = 1 ∧ ‖j x.2‖ < 1) →
      ∀ F : ∀ b : Block N, G b.1 → Germ K,
      (∀ b g, solves t b.1 b.2.val g (F b g)) → Assembly t w j N F) :
    Main t N C L j α := by
  apply II117.main117 C L t N j α
  intro hq cop testsOK nodes F sol
  have unitq : (q:C) ≠ 0 := by
    rw [Ne,CharP.cast_eq_zero_iff C l]
    intro h
    have d := Nat.dvd_gcd h (dvd_refl l)
    rw [cop.gcd_eq_one] at d
    exact hp.out.not_dvd_one d
  exact cor312 mult (prop21 hq cop testsOK) hq unitq (assemble hq cop testsOK nodes F sol)

end II150
