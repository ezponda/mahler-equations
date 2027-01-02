import MahlerEquations.ArticleI.ExternalInputs
import ArticleOne.I4BaseLinear
import ArticleOne.I4BaseDispersa
noncomputable section
namespace I4Base
open ArticleI ArticleI.Manuscript MvPolynomial Finset
open scoped Classical
variable {S : Alphabet} {I : Type} [Fintype I]

def PascalOn (T : Finset S) (f : Series) :=
  PowerSeries.constantCoeff f = 0 ∧ f = PowerSeries.X + ∑ p ∈ T, V p.val f

def weights (T : Finset S) (j : ℕ) (p : S) : K :=
  if p ∈ T then (p.val : K)^j else 0

theorem weight_ne (hs : PrimeSet S) {T : Finset S} {p : S} (j : ℕ) :
    weights T j p ≠ 0 ↔ p ∈ T := by
  have nz : (p.val : K) ≠ 0 := Nat.cast_ne_zero.mpr (hs p p.property).ne_zero
  simp [weights,nz]

theorem weight_eq (hs : PrimeSet S) {T U : Finset S} (t : T.Nonempty)
    {j k : ℕ} (e : weights T j = weights U k) : T = U ∧ j = k := by
  have a : T = U := by
    ext p
    rw [← weight_ne hs j,← weight_ne hs k,e]
  subst U
  obtain ⟨p,hp⟩ := t
  have h := congrFun e p
  simp only [weights,if_pos hp] at h
  have d : p.val ^ j = p.val ^ k := by exact_mod_cast h
  exact ⟨rfl,(pow_right_strictMono₀ (hs p p.property).one_lt).injective d⟩

theorem eulerEquation (hs : PrimeSet S) {T : Finset S} {f : Series} (hf : PascalOn T f)
    (j : ℕ) : PowerSeries.constantCoeff (euler j f) = 0 ∧
    applyOp S (den S (weights T j)) (euler j f) = PowerSeries.X := by
  have z : PowerSeries.constantCoeff (euler j f) = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply,coeffEuler,
      PowerSeries.coeff_zero_eq_constantCoeff_apply,hf.1,mul_zero]
  let L : MvPolynomial S K →+ Series :=
    ⟨⟨fun P => applyOp S P (euler j f),opZero _⟩,fun _ _ => opAdd _ _ _⟩
  have l (p : S) : L (C (-weights T j p) * X p) =
      if p ∈ T then -euler j (V p.val f) else 0 := by
    change applyOp S _ _ = _
    have a := opPrimePower hs p 1 z
    rw [pow_one,pow_one] at a
    rw [opMul hs _ _ z,opC,a,eulerDilate]
    by_cases h : p ∈ T <;> simp [weights,h]
  refine ⟨z,?_⟩
  change L (den S _) = _
  rw [den,map_add,map_sum]
  simp_rw [l]
  rw [← Finset.sum_filter,filter_mem_eq_inter,univ_inter,Finset.sum_neg_distrib]
  change applyOp S 1 _ + _ = _
  rw [opOne,← sub_eq_add_neg,sub_eq_iff_eq_add]
  ext n
  have a := congrArg (PowerSeries.coeff n) hf.2
  rw [map_add,map_sum] at a
  simp only [coeffEuler,map_add,map_sum,a,mul_add,Finset.mul_sum]
  by_cases hn : n = 1 <;> simp [PowerSeries.coeff_X,hn,eulerLet]

theorem jointEuler [ExternalInput.Evertse] (arith : I4Dispersa.PureTarget) (hs : PrimeSet S)
    (T : I → Finset S) (ne : ∀ i, (T i).Nonempty) (j : I → ℕ)
    (inj : Function.Injective fun i => (T i,j i))
    (f : I → Series) (hf : ∀ i, PascalOn (T i) (f i))
    (x : K) (hx : InDisc x) (y : I → ℂ) (v : Values (fun i => euler (j i) (f i)) x y) :
    AlgebraicIndependent K y := by
  let w := fun i => weights (T i) (j i)
  let g := fun i => euler (j i) (f i)
  let B := fun i => profile S 1 (g i)
  have nz (i : I) : w i ≠ 0 := by
    obtain ⟨p,hp⟩ := ne i
    exact fun h => (weight_ne hs (j i)).mpr hp (congrFun h p)
  have eq (i : I) := eulerEquation hs (hf i) (j i)
  have b (i : I) : RegularOperator S (B i) ∧ g i = operateRow hs (B i) PowerSeries.X :=
    singleSeed hs (eq i).1 (denPrime (nz i)).ne_zero ((eq i).2.trans (opOne _).symm)
  have inv (i : I) : (den S (w i) : RowRing S) * B i = 1 := by
    have e : applyOp S (den S (w i)) (g i) = PowerSeries.X := (eq i).2
    rw [(b i).2,operateRow_polynomial_mul] at e
    ext a
    rw [← impulseOperator_read hs,e,← impulseOperator_read hs]
    have o := operateRow_polynomial hs 1 (f := PowerSeries.X) (by simp)
    simpa [opOne] using congrArg (PowerSeries.coeff (index S a)) o.symm
  have wi : Function.Injective w := by
    intro i k h
    obtain ⟨a,d⟩ := weight_eq hs (ne i) (show weights (T i) (j i) = weights (T k) (j k) from h)
    exact inj (Prod.ext a d)
  apply (sparseIff.mpr (ofDispersa arith).2.2) S hs x hx I B (fun i => (b i).1)
    (inverses nz wi B inv) y
  intro i
  dsimp only
  rw [← (b i).2]
  exact v i
end I4Base
