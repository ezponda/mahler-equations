import ArticleOne.I4DescensoAtPlace
namespace I4Descenso
open ArticleI ArticleI.Manuscript NumberField Real Mesh
open PowerSeries (coeff)
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [NumberField K] {E : Type*} [NormedField E] [CharZero E] [CompleteSpace E]
  {I : Type} [Fintype I] {S : Alphabet} {J budget Q p d : ℕ} {ρ δ m : ℝ} {α : K}

def polyVal (Y : I → PS) (P : MvPolynomial I ℤ) (a : E) :=
  MvPolynomial.aeval (fun i => valueAt a (Y i)) (ratPoly P)

def observed (Y : I → PS) (P : MvPolynomial I ℤ) (α : K) (v : Place K) : ℝ :=
  v.elim (fun u => ‖polyVal Y P (u.embedding α)‖) (fun u => by
    let φ := FinitePlace.embedding (K := K) u.maximalIdeal
    let _ := charZero_of_injective_ringHom φ.injective
    exact ‖polyVal Y P (φ α)‖)

def filterScale (K : Type*) [Field K] [NumberField K] (cat : Catalogue S budget (boxes S J)) :=
  (2:ℝ)^placePower K (filterPower cat)

theorem compareAt (v : Place K) (φ : K →+* E) (norm : ∀ a, ‖φ a‖ = mag v a)
    (ne : α ≠ 0) (lt : mag v α < 1)
    (cat : Catalogue S budget (boxes S J)) (M : Mesh S J Q δ ρ m) (qp : 0 < Q)
    (A : Data S I) (growth : A.WeightBound p)
    (P P' : MvPolynomial I ℤ) (R : MP I) (dp : 0 < d) (eq : ratPoly P' = (d:ℚ) • R) :
    let Y := input A.columns
    let U := M.filterSide cat true
    let V := M.filterSide cat false
    let b := filterScale K cat
    let g := tailFactor (mag v α) (placePower K (filterPower cat))
    ‖valueAt (φ α) (U*V*MvPolynomial.aeval Y (ratPoly P))‖ ≤ (b*g)^2*‖polyVal Y P (φ α)‖ ∧
    ‖polyVal Y P' (φ α)‖ ≤ d*b*‖valueAt (φ α) (PowerSeries.C (coeff 0 V)*MvPolynomial.aeval Y R)‖ := by
  intro Y U V b g
  have pos := mag_pos v ne
  rw [← norm] at pos lt
  obtain ⟨C,cost⟩ := inputCost A growth
  have conv (i) := ((cost i).atPlace v φ norm).summable (by positivity) pos lt
  have side (s : Bool) : Represents (φ α) (M.filterSide cat s) (valueAt (φ α) (M.filterSide cat s)) ∧
      ‖valueAt (φ α) (M.filterSide cat s)‖ ≤ b*g := by
    have est := (sideCost cat M qp s).atPlace v φ norm
    refine ⟨⟨est.summable (by positivity) pos lt,rfl⟩,?_⟩
    simpa [valueAt,b,g,filterScale,norm] using (shiftBound est (by positivity) pos lt 0).2
  constructor
  · have eval := ((side true).1.mul (side false).1).mul (representsEval (ratPoly P) Y conv)
    rw [eval.val,norm_mul,norm_mul,sq]
    exact mul_le_mul_of_nonneg_right (mul_le_mul (side true).2 (side false).2
      (norm_nonneg _) ((norm_nonneg _).trans (side true).2)) (norm_nonneg _)
  let c := coeff 0 V
  have nz : (c:E) ≠ 0 := Rat.cast_ne_zero.mpr (filterNonzero M cat qp false)
  have scalar := (representsC (φ α) c).mul (representsEval R Y conv)
  have ident : polyVal Y P' (φ α) = ((d:E)/(c:E))*valueAt (φ α)
      (PowerSeries.C c*MvPolynomial.aeval Y R) := by
    rw [polyVal,eq,map_smul,scalar.val,Algebra.smul_def,eq_ratCast]
    field_simp
    simp [mul_comm]
  have ratio := filterRatio cat M qp v d dp
  rw [← norm,map_div₀,map_natCast,map_ratCast] at ratio
  rw [ident,norm_mul]
  exact mul_le_mul_of_nonneg_right ratio (norm_nonneg _)
theorem comparePlace (v : Place K) (ne : α ≠ 0) (lt : mag v α < 1)
    (cat : Catalogue S budget (boxes S J)) (M : Mesh S J Q δ ρ m) (qp : 0 < Q)
    (A : Data S I) (growth : A.WeightBound p)
    (P P' : MvPolynomial I ℤ) (R : MP I) (dp : 0 < d) (eq : ratPoly P' = (d:ℚ) • R) :
    let Y := input A.columns
    let U := M.filterSide cat true
    let V := M.filterSide cat false
    let b := filterScale K cat
    let g := tailFactor (mag v α) (placePower K (filterPower cat))
    readAt v α (U*V*MvPolynomial.aeval Y (ratPoly P)) ≤ (b*g)^2*observed Y P α v ∧
    observed Y P' α v ≤ d*b*readAt v α (PowerSeries.C (coeff 0 V)*MvPolynomial.aeval Y R) := by
  cases v with
  | inl v =>
    exact compareAt (.inl v) v.embedding (InfinitePlace.norm_embedding_eq v)
      ne lt cat M qp A growth P P' R dp eq
  | inr v =>
    let φ := FinitePlace.embedding (K := K) v.maximalIdeal
    let _ := charZero_of_injective_ringHom φ.injective
    exact compareAt (.inr v) φ (fun a =>
      congrArg (fun w : FinitePlace K => w a) (FinitePlace.mk_maximalIdeal v))
      ne lt cat M qp A growth P P' R dp eq
end
end I4Descenso
