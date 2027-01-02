import MahlerEquations.ArticleI.ExternalInputs
import ArticleOne.I4BaseAnalytic
namespace I4Base
open ArticleI ArticleI.Manuscript
variable {S : Alphabet} {I : Type} [Fintype I]

theorem jointPureDeriv [ExternalInput.Evertse] (arith : I4Dispersa.PureTarget) (hs : PrimeSet S)
    (T : I → Finset S) (ne : ∀ i, (T i).Nonempty) (inj : Function.Injective T)
    (f : I → Series) (hf : ∀ i, PascalOn (T i) (f i))
    (x : K) (hx : InDisc x) (m : ℕ) :
    AlgebraicIndependent K (fun i : I × Fin m =>
      iteratedDeriv i.2.val (germ (f i.1)) (embed x)) := by
  obtain ⟨z,v,ai⟩ := jointPure arith hs T ne inj f hf x hx m
  have conv (i : I) (k : ℕ) : Converges (euler k (f i)) := by
    have e := eulerEquation hs (hf i) k
    apply converges (S := S)
    apply solution
    apply purePolynomial hs
    exact ⟨e.1,den S (weights (T i) k),1,by rw [← MvPolynomial.constantCoeff_eq,origin]; exact one_ne_zero,
      e.2.trans (opOne _).symm⟩
  have eq : (fun i : I × Fin m => iteratedDeriv i.2.val (germ (f i.1)) (embed x)) = z :=
    funext fun i => analyticJet (conv i.1) hx (v i)
  rw [eq]
  exact ai
end I4Base
