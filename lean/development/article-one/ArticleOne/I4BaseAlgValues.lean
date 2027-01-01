import ArticleOne.I4BaseNoRelation
import ArticleOne.I4BaseNormRing
import ArticleOne.I4BaseFieldBridge
noncomputable section
namespace I4Base.Descent
open ArticleI I4Dispersa I4Base.Reduction
open scoped Classical
variable {J : Type} [Fintype J] [Nonempty J] {S : Alphabet}

theorem algValues (hs : PrimeSet S) (logs : LogInput S)
    (D : MvPolynomial S Alg) (hd : D.coeff 0 = 1)
    (N : J → MvPolynomial S Alg) (B : J → MvPowerSeries S Alg)
    (eq : ∀ i, (D : MvPowerSeries S Alg) * B i = N i)
    (ind : IndependentClasses B) (α : Alg) (ha : InDisc α) (β : J → Alg)
    (P : MvPolynomial J Alg) (ne : P ≠ 0) :
    MvPolynomial.eval₂Hom emb (xi B emb α β) P ≠ 0 := by
  apply overPresentations D N α β hd ha.1 ha.2 _ _ P ne
  intro L inst A M a b one da mp aa bb an ad Q q
  obtain ⟨C,l⟩ := I4Base.Norm.integralSeries (inc L) A one M B
    (fun i => by rw [da,mp]; exact eq i)
  have link := fun i => (l i).2
  have ci : IndependentClasses C := classes L B C link ind
  obtain ⟨w⟩ := model A one C (fun i => ⟨M i,(l i).1⟩)
  have ve : xi C (place L) a b = xi B emb α β := by
    funext i
    have e := values L B C link (index S) a b i
    rw [aa,bb] at e
    exact e
  rw [← ve]
  exact I4Base.First.noRelation w hs logs ci an ad b Q q
end I4Base.Descent
