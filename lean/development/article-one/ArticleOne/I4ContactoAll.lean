import ArticleOne.I4ContactoInterval
open ArticleI MvPolynomial Finset Real
open scoped Classical
namespace I4Contacto
noncomputable section
variable {S : Alphabet} {L : Labels} {ι : Type} [Fintype ι]

theorem allPositive (hs : PrimeSet S) (x : S) (u : Expn S) (r : ℝ)
    (slope : log x.val < r) (wu : logWeight hs x r u = 0) (px : 0 < u x)
    (U : MvPolynomial S K) (N : ι → L → MvPolynomial S K) (f : ι → Series)
    (z : ∀ i, PowerSeries.constantCoeff (f i) = 0)
    (eq : ∀ i, applyOp S (1-X x*U) (f i) = expression S L (N i))
    (cone : ∀ b ∈ (1-X x*U).support, logWeight hs x r b ≤ 0)
    (fast : FastList x (logWeight hs x r) (1-X x*U) N) :
    ∃ B : ℕ, ∀ n ≥ B*u x,
      ∀ g : Rot x.val, IsPrimitiveRoot (rootVal x.val g) (x.val^(n)) →
      ∀ D, 2*D < index S u ^ (n / u x-B) →
        rowTestZ D (fun i => increment (f i) g) := by
  obtain ⟨H,unif⟩ := uniformCertificates x (logWeight hs x r) U N
  have c (w : ι → K) (h : ∃ i, w i ≠ 0) :
      ∃ a : L, RayCertificate x (logWeight hs x r) H (1-X x*U) (∑ i, w i • N i a) := by
    obtain ⟨a,ha⟩ := fastEntry x _ _ (fun j => ∑ i, w i • N i j) (fast w h)
    exact ⟨a,unif w a (fastReduced x _ _ _ (logInject hs x r)
      (by rw [sub_sub_cancel]; exact dvd_mul_right _ _) cone ha)⟩
  obtain ⟨B,M,test⟩ := intervalTest hs x u r slope wu px U N f cone (H+1+H)
  let J := B+M+H+1
  refine ⟨J,?_⟩
  intro n hn g prim D big
  let k := n / u x + 1
  have large := (Nat.le_div_iff_mul_le px).mpr hn
  have lower : (k-1)*u x ≤ n := by simpa [k] using Nat.div_mul_le_self n (u x)
  have upper : n ≤ k*u x := by
    unfold k
    rw [Nat.add_mul,one_mul,Nat.mul_comm]
    have := Nat.mod_add_div n (u x)
    have := Nat.mod_lt n px
    omega
  unfold J at large
  have kb : B ≤ k := by unfold k; omega
  have kh : H+1 < k := by unfold k; omega
  apply test k kb n upper g prim _ _ D
  · exact big.trans_le (Nat.pow_le_pow_right (indexPos hs u) (by unfold k J; omega))
  · exact (show D < index S u ^ (n / u x-J) by omega).trans_le
      (Nat.pow_le_pow_right (indexPos hs u) (by unfold k J; omega))
  swap
  · intro w hw
    obtain ⟨a,ha⟩ := c w hw
    exact ⟨a,intervalDetect x _ u (logInject hs x r) wu px U N w a kh lower ha⟩
  intro i
  have ge : g^(x.val^(n)) = 1 := by
    apply Subtype.ext
    apply Units.ext
    change ((g.val^(x.val^(n)) : Kˣ) : K) = 1
    rw [Units.val_pow_eq_pow_val]
    exact prim.pow_eq_one
  refine (incrementFormula hs x U (z i) _ g ge).trans ?_
  rw [eq i,expressionAction hs,expression,expression]
  simp only [increment,map_sum,← sum_sub_distrib]
  exact sum_congr rfl fun j _ => cutIncrement hs x _ _ g ge _
