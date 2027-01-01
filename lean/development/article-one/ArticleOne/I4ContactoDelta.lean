import ArticleOne.I4ContactoAll
open ArticleI MvPolynomial Finset Real
open scoped Classical
namespace I4Contacto
noncomputable section
variable {S : Alphabet} {L : Labels} {ι : Type} [Fintype ι]

lemma rayDelta (hs : PrimeSet S) (x : S) (u : Expn S) (r : ℝ)
    (slope : log x.val < r) (wu : logWeight hs x r u = 0) (px : 0 < u x) (J : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ n ≥ J*u x, ∀ D : ℕ, (D : ℝ) < δ * exp r ^ n →
      2*D < index S u ^ (n / u x-J) := by
  have pos : 0 < r := (log_nonneg (by exact_mod_cast (hs _ x.property).pos : (1:ℝ) ≤ x.val)).trans_lt slope
  change log (index S u)-u x*r = 0 at wu
  have pu : (0:ℝ) < index S u := by exact_mod_cast indexPos hs u
  refine ⟨exp (-((J:ℝ)+1)*u x*r)/2,by positivity,?_⟩
  intro n hn D h
  have l := (Nat.le_div_iff_mul_le px).mpr hn
  have a : (n:ℝ) ≤ (↑(n / u x) + 1 : ℝ)*u x := by
    have e : n ≤ (n / u x + 1)*u x := by
      rw [Nat.add_mul,one_mul,Nat.mul_comm]
      have := Nat.mod_add_div n (u x)
      have := Nat.mod_lt n px
      omega
    exact_mod_cast e
  have b : exp (-((J:ℝ)+1)*u x*r) * exp r ^ n ≤ (index S u : ℝ) ^ (n / u x-J) := by
    rw [← exp_nat_mul,← exp_add]
    conv_rhs => rw [← exp_log (pow_pos pu (n / u x-J)),log_pow,Nat.cast_sub l,sub_eq_zero.mp wu]
    apply exp_le_exp.mpr
    linear_combination r*a
  have c : (2:ℝ)*D < (index S u : ℝ) ^ (n / u x-J) := by linarith
  exact_mod_cast c
theorem positiveDelta (hs : PrimeSet S) (x : S) (u : Expn S) (r : ℝ)
    (slope : log x.val < r) (wu : logWeight hs x r u = 0) (px : 0 < u x)
    (U : MvPolynomial S K) (N : ι → L → MvPolynomial S K) (f : ι → Series)
    (z : ∀ i, PowerSeries.constantCoeff (f i) = 0)
    (eq : ∀ i, applyOp S (1-X x*U) (f i) = expression S L (N i))
    (cone : ∀ b ∈ (1-X x*U).support, logWeight hs x r b ≤ 0)
    (fast : FastList x (logWeight hs x r) (1-X x*U) N) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀,
      ∀ g : Rot x.val, IsPrimitiveRoot (rootVal x.val g) (x.val^(n)) →
      ∀ D : ℕ, (D : ℝ) < δ * exp r ^ n →
        rowTestZ D (fun i => increment (f i) g) := by
  obtain ⟨J,t⟩ := allPositive hs x u r slope wu px U N f z eq cone fast
  obtain ⟨δ,p,h⟩ := rayDelta hs x u r slope wu px J
  exact ⟨δ,p,J*u x,fun n hn g prim D d => t n hn g prim D (h n hn D d)⟩
