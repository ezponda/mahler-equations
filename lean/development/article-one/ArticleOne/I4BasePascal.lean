import MahlerEquations.ArticleI.ExternalInputs
import ArticleOne.I4BaseRows
import ArticleOne.I4BaseEuler
noncomputable section
namespace I4Base
open ArticleI MvPolynomial Finset
open scoped Classical
variable {S : Alphabet} {N : S → ℕ}

theorem shiftIndex (a : Grid N) (h : ¬ Outer a) (p : S) :
    index S (advance a h p).val = index S a.val * p.val := by
  unfold advance
  rw [indexAdd]
  congr 1
  rw [index,Finset.prod_eq_single p]
  · simp
  · intro j _ hj
    simp [Ne.symm hj]
  · exact fun hn => (hn (mem_univ _)).elim

def shifts (N : S → ℕ) (f : Series) (a : Grid N) := V (index S a.val) f

theorem shiftRows (hs : PrimeSet S) {f : Series} (hf : PascalOn (S := S) univ f)
    (a : Grid N) (h : ¬ Outer a) :
    shifts N f a = ((Polynomial.X ^ index S a.val : Polynomial K) : Series) +
      ∑ p, shifts N f (advance a h p) := by
  have d := (indexPos hs a.val).ne'
  unfold shifts
  conv => lhs; rw [hf.2,Vexpand d,map_add,map_sum]
  rw [← Vexpand d,VX d]
  congr 1
  apply Finset.sum_congr rfl
  intro p _
  rw [← Vexpand d,Vcompose d (hs p p.property).ne_zero,shiftIndex]

theorem evalRows (hs : PrimeSet S) {f : Series} (hf : PascalOn (S := S) univ f)
    {x : K} {y : Grid N → ℂ} (v : Values (shifts N f) x y)
    (a : Grid N) (h : ¬ Outer a) :
    y a = embed (x ^ index S a.val) + ∑ p, embed (1:K) * y (advance a h p) := by
  have u := polynomialSum (Polynomial.X ^ index S a.val) x
  have t := linearSum (f := fun p => shifts N f (advance a h p)) (α := x)
    (y := fun p => y (advance a h p)) (fun p => v _) (fun _ => 1)
  have l := u.add t
  have z := v a
  rw [shiftRows hs hf a h] at z
  apply z.unique
  unfold term
  simpa only [one_smul,Polynomial.eval_pow,Polynomial.eval_X,term,map_add,add_mul] using l

theorem pascalBox [ExternalInput.Evertse] (arith : I4Dispersa.PureTarget) (hs : PrimeSet S)
    (N : S → ℕ) {f : Series} (hf : PascalOn (S := S) univ f) (x : K) (hx : InDisc x) :
    ∃ y : Grid N → ℂ, Values (shifts N f) x y ∧
      AlgebraicIndependent K (y ∘ (Subtype.val : Rim N → Grid N)) ∧
      Algebra.trdeg K (IntermediateField.adjoin K (Set.range y)) =
        (((∏ p, N p) - ∏ p, (N p - 1) : ℕ) : Cardinal) ∧
      RingHom.ker (aeval y : MvPolynomial (Grid N) K →ₐ[K] ℂ).toRingHom =
        localRows (fun _ => 1) (fun a : Grid N => x ^ index S a.val) := by
  have e : applyOp S (den S (fun _ => 1)) f = PowerSeries.X := by
    have w : weights (S := S) univ 0 = fun _ => 1 := by ext; simp [weights]
    rw [← w]
    exact (eulerEquation hs hf 0).2
  obtain ⟨u,v,ai⟩ := boundaryValues arith hs (N := N) (w := fun _ => 1)
    (fun _ => one_ne_zero) (fun i : Rim N => i.val.val)
    (fun _ _ h => Subtype.ext (Subtype.ext h)) (fun i => i.val.property)
    (fun i => i.property) f hf.1 e x hx
  have conv : Converges f := converges (S := S) (solution (purePolynomial hs
    ⟨hf.1,den S (fun _ => 1),1,by rw [← constantCoeff_eq,origin]; exact one_ne_zero,e.trans (opOne _).symm⟩))
  have vv (a : Grid N) : ∃ t, HasSum (term (shifts N f a) (embed x)) t := by
    have h := conv (embed x ^ index S a.val)
      (by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hx.2 (indexPos hs a.val).ne')
    exact ⟨_,(Vsum (indexPos hs a.val)).mpr h.of_norm.hasSum⟩
  choose y hy using vv
  have eq : y ∘ (Subtype.val : Rim N → Grid N) = u :=
    funext fun i => ((Vsum (indexPos hs i.val.val)).mp (hy i.val)).unique (v i)
  rw [← eq] at ai
  exact ⟨y,hy,ai,eliminateGrid _ _ y (evalRows hs hf hy) ai⟩
end I4Base
