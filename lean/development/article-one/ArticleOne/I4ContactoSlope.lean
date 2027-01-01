import ArticleOne.I4ContactoFast
open ArticleI MvPolynomial Finset Real
open scoped Classical
namespace I4Contacto
noncomputable section
variable {S : Alphabet} {L : Labels} {ι : Type} [Fintype ι]

lemma slowMul (x : S) (W : WeightFn S) (P Q : MvPolynomial S K)
    (p : Slow x W P) (q : Slow x W Q) : Slow x W (P*Q) := by
  constructor
  · have h := dvd_add p.1 (dvd_mul_of_dvd_right q.1 P)
    rwa [mul_sub,mul_one,sub_add_sub_cancel] at h
  intro b hb ne
  have t := mem_support_iff.mp hb
  rw [coeff_mul] at t
  obtain ⟨⟨a,c⟩,mem,e⟩ := exists_ne_zero_of_sum_ne_zero t
  have eq : a+c=b := mem_antidiagonal.mp mem
  have u := p.2 a (mem_support_iff.mpr (left_ne_zero_of_mul e))
  have v := q.2 c (mem_support_iff.mpr (right_ne_zero_of_mul e))
  rw [← eq,map_add]
  by_cases z : a = 0
  · rw [z,map_zero,zero_add]
    exact v (by intro h; apply ne; rw [← eq,z,h,add_zero])
  by_cases y : c = 0
  · rw [y,map_zero,add_zero]; exact u z
  exact add_neg (u z) (v y)

lemma fastEntry (x : S) (W : WeightFn S) (D : MvPolynomial S K) (N : L → MvPolynomial S K)
    (fast : ∀ B, Slow x W B → ¬ ∀ a, D ∣ B*N a) :
    ∃ a, ∀ B, Slow x W B → ¬ D ∣ B*N a := by
  by_contra! h
  choose B s d using h
  apply fast (∏ a, B a)
  · suffices ∀ t : Finset L, Slow x W (∏ a ∈ t, B a) from this _
    intro t
    induction t using Finset.induction_on with
    | empty => simp [Slow]
    | @insert a t ha ih => rw [prod_insert ha]; exact slowMul x W _ _ (s a) ih
  intro a
  exact (d a).trans (mul_dvd_mul_right (dvd_prod_of_mem B (mem_univ a)) _)

def FastList (x : S) (W : WeightFn S) (D : MvPolynomial S K) (N : ι → L → MvPolynomial S K) :=
  ∀ w : ι → K, (∃ i, w i ≠ 0) → ∀ B, Slow x W B → ¬ ∀ a, D ∣ B*(∑ i, w i • N i a)

theorem positiveIncrement (hs : PrimeSet S) (x : S) (u : Expn S) (r : ℝ)
    (slope : log x.val < r) (wu : logWeight hs x r u = 0) (px : 0 < u x)
    (U : MvPolynomial S K) (N : ι → L → MvPolynomial S K) (f : ι → Series)
    (z : ∀ i, PowerSeries.constantCoeff (f i) = 0)
    (eq : ∀ i, applyOp S (1-X x*U) (f i) = expression S L (N i))
    (cone : ∀ b ∈ (1-X x*U).support, logWeight hs x r b ≤ 0)
    (fast : FastList x (logWeight hs x r) (1-X x*U) N) :
    ∃ B M : ℕ, ∀ k ≥ B,
      ∀ g : Rot x.val, IsPrimitiveRoot (rootVal x.val g) (x.val^(k*u x)) →
      ∀ D, 2*D < index S u ^ (k-B) → D < index S u ^ (k-M) →
        rowTestZ D (fun i => increment (f i) g) := by
  obtain ⟨H,unif⟩ := uniformCertificates x (logWeight hs x r) U N
  have c (w : ι → K) (h : ∃ i, w i ≠ 0) :
      ∃ a : L, RayCertificate x (logWeight hs x r) H (1-X x*U) (∑ i, w i • N i a) := by
    obtain ⟨a,ha⟩ := fastEntry x _ _ (fun j => ∑ i, w i • N i j) (fast w h)
    exact ⟨a,unif w a (fastReduced x _ _ _ (logInject hs x r)
      (by rw [sub_sub_cancel]; exact dvd_mul_right _ _) cone ha)⟩
  obtain ⟨B,M,test⟩ := certifiedRayTest hs x u r slope wu px U N f cone H c
  refine ⟨B,M,?_⟩
  intro k hk g prim
  apply test k hk g prim
  intro i
  have ge : g^(x.val^(k*u x)) = 1 := by
    apply Subtype.ext
    apply Units.ext
    change ((g.val^(x.val^(k*u x)) : Kˣ) : K) = 1
    rw [Units.val_pow_eq_pow_val]
    exact prim.pow_eq_one
  refine (incrementFormula hs x U (z i) _ g ge).trans ?_
  rw [eq i,expressionAction hs,expression,expression]
  simp only [increment,map_sum,← sum_sub_distrib]
  exact sum_congr rfl fun j _ => cutIncrement hs x _ _ g ge _
