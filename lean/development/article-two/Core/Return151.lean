import Core.Place151
import Core.Spread151
import Core.Skeleton150
import MahlerII.Mult.LogBound
noncomputable section
namespace II151
open II150 II105 MvPolynomial
variable {K L C : Type} [Field K] [NormedField L] [Field C]

theorem normalize {J : Type} (j : K →+* L) (R : Subring K) (ρ : R →+* C)
    (ring : ∀ x : K, x ∈ R ↔ ‖j x‖ ≤ 1) (P : MvPolynomial J K) (nz : P ≠ 0) :
    ∃ (c : K) (U : MvPolynomial J R), c ≠ 0 ∧
      MvPolynomial.map R.subtype U = MvPolynomial.C c * P ∧
      MvPolynomial.map ρ U ≠ 0 ∧ (MvPolynomial.map ρ U).totalDegree ≤ P.totalDegree := by
  classical
  have ne : P.support.Nonempty := by
    by_contra e
    apply nz
    ext i
    rw [AddMonoidAlgebra.coeff_zero]
    exact notMem_support_iff.mp (fun h => e ⟨i,h⟩)
  obtain ⟨a,ha,hm⟩ := Finset.exists_max_image P.support (fun i => ‖j (P.coeff i)‖) ne
  have n := mem_support_iff.mp ha
  have h (i : J →₀ ℕ) : (P.coeff a)⁻¹ * P.coeff i ∈ R := by
    apply (ring _).mpr
    rw [map_mul,map_inv₀,norm_mul,norm_inv,inv_mul_eq_div]
    apply (div_le_one (norm_pos_iff.mpr ((map_ne_zero j).mpr n))).mpr
    by_cases e : i ∈ P.support
    · exact hm i e
    rw [notMem_support_iff.mp e,map_zero,norm_zero]
    exact norm_nonneg _
  let b := fun i => (⟨_,h i⟩ : R)
  let U := ∑ i ∈ P.support, monomial i (b i)
  have f (i) : U.coeff i = b i := by
    unfold U
    rw [coeff_sum,Finset.sum_eq_single i]
    · simp [coeff_monomial]
    · intro k _ hki
      simp [coeff_monomial,hki]
    · intro e
      rw [coeff_monomial,ite_eq_left rfl]
      apply Subtype.ext
      change (P.coeff a)⁻¹ * P.coeff i = 0
      rw [notMem_support_iff.mp e,mul_zero]
  refine ⟨_,U,inv_ne_zero n,?_,?_,?_⟩
  · ext i
    rw [coeff_map,f,coeff_C_mul]
    rfl
  · intro e
    have r := congrArg (fun Q : MvPolynomial J C => Q.coeff a) e
    have one : b a = 1 := Subtype.ext (inv_mul_cancel₀ n)
    rw [coeff_map,f,one,map_one,AddMonoidAlgebra.coeff_zero] at r
    exact one_ne_zero r
  · apply Finset.sup_mono
    apply Set.Subset.trans (support_map_subset _ _)
    intro i hi
    by_contra e
    apply mem_support_iff.mp hi
    rw [f]
    apply Subtype.ext
    change (P.coeff a)⁻¹ * P.coeff i = 0
    rw [notMem_support_iff.mp e,mul_zero]
theorem compat {R : Type} [CommRing R] {J : Type} (f : R →+* K)
    (Y : J → PowerSeries R) (P : MvPolynomial (Option J) R) :
    PowerSeries.map f (aeval (fun o : Option J => o.elim PowerSeries.X Y) P) =
      germ (PowerSeries.map f ∘ Y) (MvPolynomial.map f P) := by
  unfold germ
  induction P using induction_on with
  | C a =>
    rw [aeval_C,map_C,aeval_C]
    exact PowerSeries.map_C f a
  | add P Q a b => rw [map_add,map_add,a,b,map_add,map_add]
  | mul_X P i a =>
    rw [map_mul,map_mul,a,map_mul,map_mul,map_X,aeval_X,aeval_X]
    cases i
    · simp
    · rfl

variable {l : ℕ} [hp : Fact l.Prime] [CharZero K] [NormedAlgebra ℚ_[l] L]
    [Algebra (ZMod l) C] {I : Type} {G : I → Type} {j : K →+* L}
theorem primitiveAt (s : Columns l j G)
    (R : Subring K) (ρ : R →+* C) (ring : ∀ x : K, x ∈ R ↔ ‖j x‖ ≤ 1)
    (f : II119.base l j →+* R) (inc : R.subtype.comp f = (II119.base l j).subtype)
    (red : ρ.comp f = (algebraMap (ZMod l) C).comp (II119.residue l j))
    {d : ℕ} (P : TestPoly K s.dim) (nz : P ≠ 0) (deg : P.totalDegree ≤ d) :
    Primitive s C P d := by
  obtain ⟨c,U,cn,e,n,b⟩ := normalize j R ρ ring P nz
  let Y := PowerSeries.map f ∘ lifted s
  refine ⟨R,ρ,c,U,aeval (fun o : Option (Fin s.dim) => o.elim PowerSeries.X Y) U,
    cn,e,n,b.trans deg,?_,?_⟩
  · have h : PowerSeries.map R.subtype ∘ Y = integralY s := by
      funext i
      unfold integralY
      rw [← inc, PowerSeries.map_comp]
      rfl
    rw [compat,h,e,germ,map_mul,aeval_C]
    rfl
  · have h : PowerSeries.map ρ ∘ Y = reduced C s := by
      funext i
      unfold reduced
      rw [← red,PowerSeries.map_comp]
      rfl
    rw [compat,h]
open MahlerII.Mult
abbrev CostPoly := MvPolynomial (Fin 3) ℝ
def price (q : ℕ) (n D Δ : CostPoly) : CostPoly :=
  42*n^4*(D + MvPolynomial.C (Real.log q) + n*Δ + n^2*(2*n))
theorem logBound {q t D Δ : ℕ} (hq : 2 ≤ q) (hD : 2 ≤ D) (hΔ : 2 ≤ Δ) :
    let n : ℝ := ((t+1 : ℕ) : ℝ)
    Real.log (2 + (explicitBound q t D Δ : ℝ)) ≤
      42*n^4*(Real.log D + Real.log q + n*Real.log Δ + n^2*Real.log (2*n)) := by
  have h := poly_of_explicit (t+1) q Δ D (explicitBound q t D Δ) (by omega) hq hΔ hD le_rfl
  have h' : (2 + (explicitBound q t D Δ : ℝ)) ≤ ((Lam (t+1) q Δ D : ℕ) : ℝ) ^ (42 * (t+1)^4) := by
    rw [add_comm]
    exact_mod_cast h
  apply (Real.log_le_log (by positivity) h').trans_eq
  rw [Real.log_pow]
  unfold Lam
  push_cast
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity)
    (by positivity), Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
  push_cast
  ring

theorem budget {q t D Δ M d m : ℕ} {ns : Fin m → ℕ} {nB dB δB : CostPoly}
    (hq : 2 ≤ q) (hd : 2 ≤ d) (hΔ : 2 ≤ Δ)
    (n : ((t+1 : ℕ) : ℝ) ≤ cost nB ns D M)
    (d' : Real.log d ≤ cost dB ns D M)
    (δ : Real.log Δ ≤ cost δB ns D M) :
    Real.log (2 + (explicitBound q t d Δ : ℝ)) ≤ cost (price q nB dB δB) ns D M := by
  refine (logBound hq hd hΔ).trans ?_
  have c : cost (price q nB dB δB) ns D M =
      42*(cost nB ns D M)^4*(cost dB ns D M + Real.log q +
        cost nB ns D M * cost δB ns D M + (cost nB ns D M)^2*(2*cost nB ns D M)) := by
    simp only [price,cost,map_mul,map_add,map_pow,map_ofNat,eval_C]
  rw [c]
  have np : 0 ≤ cost nB ns D M := le_trans (by positivity) n
  have qp := Real.log_nonneg (show (1:ℝ) ≤ q by exact_mod_cast (by omega : 1 ≤ q))
  have dp := Real.log_nonneg (show (1:ℝ) ≤ d by exact_mod_cast (by omega : 1 ≤ d))
  have sp := Real.log_nonneg (show (1:ℝ) ≤ Δ by exact_mod_cast (by omega : 1 ≤ Δ))
  have zp := Real.log_nonneg (show (1:ℝ) ≤ 2*((t+1:ℕ):ℝ) by push_cast; linarith [(Nat.cast_nonneg (α:=ℝ) t)])
  have ep := sp.trans δ
  have fp := dp.trans d'
  have l : Real.log (2*((t+1:ℕ):ℝ)) ≤ 2*cost nB ns D M :=
    (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
  gcongr
open II106 II107 II108
variable [CharP C l] [IsAlgClosed C] [IsAlgClosure ℚ_[l] L]
    {Ω E : Type} [Field Ω] [Field E] {q : ℕ} {N : I → Set (K × K)}

theorem primitive (s : Columns l j G) {d : ℕ} (P : TestPoly K s.dim)
    (nz : P ≠ 0) (deg : P.totalDegree ≤ d) : Primitive s C P d := by
  obtain ⟨R,ρ,ring,f,inc,red⟩ := place l C j
  exact primitiveAt s R ρ ring f inc red P nz deg
structure Frame (t : Data l q I G) (w : World C Ω E) (j : K →+* L)
    {m : ℕ} (u : Fin m → Index q G N) (Z : Fin m → PowerSeries K)
    (D M : ℕ) (nB dB δB : CostPoly) where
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
  system : II108.FiniteSystem q cols.dim sys.Δ (reduced C cols) sys.den sys.num
  scalar : Local21 t w → scalarGeneric cols w
  density : Local21 t w → dense (kernels cols w sys)
  translation : scalarGeneric cols w → kernels cols w sys ⊆ stabilizer cols w
  size : ((cols.dim+1 : ℕ) : ℝ) ≤ cost nB (lab ∘ u) D M
  testSize : Real.log d ≤ cost dB (lab ∘ u) D M
  mapSize : Real.log sys.Δ ≤ cost δB (lab ∘ u) D M

def Plan (t : Data l q I G) (w : World C Ω E) (j : K →+* L)
    (N : I → Set (K × K)) (F : ∀ b : Block N, G b.1 → Germ K) :=
  ∀ (T : Finset (Σ b : Block N, G b.1)) (J : ℕ),
    ∃ nB dB δB : CostPoly, ∀ (m D M : ℕ) (e : Fin m ↪ Window N G q T J),
    0 < m → 2 ≤ D → (∀ i, lab (e i).val ≤ M) →
    Nonempty (Frame t w j (fun i => (e i).val) (fun i => series F (e i).val) D M nB dB δB)

theorem assemble {t : Data l q I G} {w : World C Ω E} {F : ∀ b : Block N, G b.1 → Germ K}
    (hq : 2 ≤ q) (plan : Plan t w j N F) : Assembly t w j N F := by
  intro T J
  obtain ⟨nB,dB,δB,h⟩ := plan T J
  refine ⟨price q nB dB δB,?_⟩
  intro m D M e hm hD hM
  obtain ⟨s⟩ := h m D M e hm hD hM
  exact ⟨{ cols := s.cols, layout := s.layout, cover := s.cover, children := s.children
           positive := s.positive, sys := s.sys, delta := s.delta, d := s.d, degree := s.degree
           rows := s.rows, support := s.support, pull := s.pull, formula := s.formula
           faithful := s.faithful, agrees := s.agrees, degreePull := s.degreePull
           primitive := fun P nz deg => primitive s.cols P nz deg
           system := s.system, scalar := s.scalar, density := s.density, translation := s.translation
           spread := spread s.cols w
           budget := budget hq s.degree s.delta s.size s.testSize s.mapSize }⟩

variable [Algebra K ℂ] [Algebra.IsAlgebraic ℚ K] [IsAlgClosed K]
    [Algebra.IsAlgebraic (ZMod l) C] [∀ i, Nonempty (G i)]
theorem main151 (t : Data l q I G) (w : World C Ω E) (N : I → Set (K × K))
    (j : K →+* L) (α : K) (mult : A1 C)
    (prop21 : 2 ≤ q → Nat.Coprime q l → tests C t → Local21 t w)
    (plan : 2 ≤ q → Nat.Coprime q l → tests C t →
      (∀ i, ∀ x ∈ N i, ‖j x.1‖ = 1 ∧ ‖j x.2‖ < 1) →
      ∀ F : ∀ b : Block N, G b.1 → Germ K,
      (∀ b g, solves t b.1 b.2.val g (F b g)) → Plan t w j N F) :
    Main t N C L j α := by
  exact II150.main150 t w N j α mult prop21 fun hq cop h nodes F sol =>
    assemble hq (plan hq cop h nodes F sol)
