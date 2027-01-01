import ArticleOne.I4ContactoIntegration
open ArticleI MvPolynomial Finset Real
open scoped Classical
namespace I4Contacto
noncomputable section
variable {S : Alphabet} {L : Labels} {ι Y : Type} [Fintype ι]

theorem contactFromUpper [Fintype Y] (hs : PrimeSet S) (x : S) (u : Expn S) (r : ℝ)
    (slope : log x.val < r) (wu : logWeight hs x r u = 0) (px : 0 < u x)
    (U : MvPolynomial S K) (N : ι → L → MvPolynomial S K) (f : ι → Series)
    (z : ∀ i, PowerSeries.constantCoeff (f i) = 0)
    (eq : ∀ i, applyOp S (1-X x*U) (f i) = expression S L (N i))
    (cone : ∀ b ∈ (1-X x*U).support, logWeight hs x r b ≤ 0)
    (fast : FastList x (logWeight hs x r) (1-X x*U) N)
    (y : Y → Series) (upper : upperClearing x.val (u x) (index S u) y f)
    (fy : ∀ j, y j ∈ fixedMod x.val) (fx : ∀ i, f i ∈ fixedMod x.val)
    (li : LinearIndependent K (cl ∘ Sum.elim y f)) (hy : contactList y) :
    contactList (Sum.elim y f) :=
  positiveContact (hs _ x.property) fy fx li
    (sampleStep (sampleFromUpper hs x u r slope wu px U N f z eq cone fast y upper)) hy
