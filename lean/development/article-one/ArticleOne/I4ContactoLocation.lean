import ArticleOne.I4ContactoSupport
open ArticleI
open scoped Classical
namespace I4Contacto
noncomputable section
variable {S : Alphabet} {x : S} {u b : Expn S} {n : ℕ} {r A C : ℝ}

structure Located (hs : PrimeSet S) (x : S) (u : Expn S) (r A C : ℝ)
    (n : ℕ) (b : Expn S) : Prop where
  low : b x < n
  top : logWeight hs x r b ≤ C
  near : ∀ j, |deviation x j u b| ≤ C - A*logWeight hs x r b

lemma powerIndex (u : Expn S) (a : ℕ) :
    index S (a • u) = (index S u)^a := by
  induction a with
  | zero => simp [index]
  | succ a ih => rw [succ_nsmul,indexAdd,ih,pow_succ]

lemma indexDiv (a b : Expn S) (h : ∀ j, a j ≤ b j) : index S a ∣ index S b := by
  have t : a ≤ b := h
  exact ⟨index S (b-a),by rw [← indexAdd,add_tsub_cancel_of_le t]⟩

lemma rayDiv (u b : Expn S) {k J : ℕ}
    (h : ∀ j, (k : ℝ)*u j ≤ b j + (J : ℝ)) :
    index S u ^ (k-J) ∣ index S b := by
  rw [← powerIndex]
  apply indexDiv
  intro j
  have le : k*u j ≤ b j + J := by exact_mod_cast h j
  rw [Finsupp.smul_apply,smul_eq_mul,Nat.sub_mul]
  by_cases z : u j = 0
  · simp [z]
  have := Nat.le_mul_of_pos_right J (Nat.pos_of_ne_zero z)
  omega

lemma scaleDefect {hs : PrimeSet S} (loc : Located hs x u r A C n b)
    {M K : ℝ} (m : 0 < M) (small : M ≤ r)
    (lb : n*r-K ≤ Real.log (index S b)) :
    (n : ℝ)-b x ≤ (K+C)/M ∧ -K ≤ logWeight hs x r b := by
  have low : (b x : ℝ) ≤ n := by exact_mod_cast loc.low.le
  have top := loc.top
  change Real.log (index S b) - b x*r ≤ C at top
  change _ ∧ -K ≤ Real.log (index S b) - b x*r
  constructor
  · rw [le_div_iff₀ m]
    nlinarith
  · nlinarith

theorem nearDivisors (hs : PrimeSet S) (x : S) (u : Expn S) (r A C K : ℝ)
    (pr : 0 < r) (pa : 0 ≤ A) (px : 0 < u x) :
    ∃ J : ℕ, ∀ k (b : Expn S), Located hs x u r A C (k*u x) b →
      ((k*u x : ℕ) : ℝ)*r-K ≤ Real.log (index S b) →
      index S u ^ (k-J) ∣ index S b := by
  obtain ⟨M,_,all⟩ := finiteUpper (Finset.univ : Finset S)
    (fun j => (((K+C)/r)*u j + (C+A*K))/(u x : ℝ))
  obtain ⟨J,hJ⟩ := exists_nat_gt M
  refine ⟨J,?_⟩
  intro k b loc lb
  obtain ⟨t,z⟩ := scaleDefect loc pr le_rfl lb
  apply rayDiv
  intro j
  have e := (all j (Finset.mem_univ _)).trans hJ.le
  have xp : (0 : ℝ) < u x := by exact_mod_cast px
  rw [div_le_iff₀ xp] at e
  have h := (abs_le.mp (loc.near j)).1
  change _ ≤ (u x : ℝ)*b j - (u j : ℝ)*b x at h
  rw [Nat.cast_mul] at t
  apply le_of_mul_le_mul_left _ xp
  nlinarith [mul_le_mul_of_nonneg_right t (Nat.cast_nonneg (u j) : (0:ℝ) ≤ u j),
    mul_le_mul_of_nonneg_left z pa]

lemma offAxis (hs : PrimeSet S) (x : S) (u : Expn S) :
    index S u = x.val^(u x) * index S (u.erase x) ∧
    x.val.Coprime (index S (u.erase x)) := by
  constructor
  · have e : index S (Finsupp.single x (u x)) = x.val^(u x) := by
      rw [index,Finset.prod_eq_single x,Finsupp.single_eq_same]
      · intro j _ ne
        rw [Finsupp.single_eq_of_ne ne,pow_zero]
      · simp
    rw [← e,← indexAdd,Finsupp.single_add_erase]
  · have hp := hs x.val x.property
    apply hp.coprime_iff_not_dvd.mpr
    intro v
    have e := (hp.pow_dvd_iff_le_factorization (indexPos hs (u.erase x)).ne').mp
      (show x.val^1 ∣ index S (u.erase x) by simpa using v)
    simp [indexFactor hs] at e

open Real
lemma candidateSize (hs : PrimeSet S) (x : S) (u b : Expn S) {k f : ℕ}
    (fp : 0 < f) (h : index S (u.erase x)^k ∣ index S b*f) :
    k*log (index S (u.erase x)) + b x * log x.val ≤ log (index S b) + log f := by
  have hp := (hs _ x.property).pos
  have ht := indexPos hs (u.erase x)
  have he := indexPos hs b
  have dv := (((offAxis hs x u).2.pow_right k).pow_left (b x)).mul_dvd_of_dvd_of_dvd
    (dvd_mul_of_dvd_left (show x.val^(b x) ∣ index S b from ⟨_,(offAxis hs x b).1⟩) f) h
  have l := Nat.le_of_dvd (Nat.mul_pos he fp) dv
  have e := Real.log_le_log (x := (x.val:ℝ)^(b x)*(index S (u.erase x):ℝ)^k)
    (y := (index S b:ℝ)*f) (by positivity) (by exact_mod_cast l)
  rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
    Real.log_pow,Real.log_pow,add_comm] at e
  exact e

lemma candidateLarge (hs : PrimeSet S) (x : S) (u : Expn S) (r A C H : ℝ)
    (slope : log x.val < r) (wu : logWeight hs x r u = 0)
    {k J f : ℕ} (hj : J ≤ k) (fp : 0 < f) (fh : log f ≤ H)
    (loc : Located hs x u r A C (k*u x) b)
    (dv : index S (u.erase x)^(k-J) ∣ index S b*f) :
    ((k*u x : ℕ) : ℝ)*r -
      (J*log (index S (u.erase x)) + H +
        (J*log (index S (u.erase x)) + H + C)/(r-log x.val)*log x.val) ≤ log (index S b) := by
  have eq : log (index S (u.erase x)) = u x * (r-log x.val) := by
    change log (index S u) - u x*r = 0 at wu
    have hp := (hs _ x.property).pos
    have he := indexPos hs (u.erase x)
    rw [(offAxis hs x u).1,Nat.cast_mul,Nat.cast_pow,log_mul (by positivity) (by positivity),
      log_pow] at wu
    linarith
  have e := candidateSize hs x u b fp dv
  rw [Nat.cast_sub hj] at e
  have hi := loc.top
  change log (index S b) - b x*r ≤ C at hi
  have gap : ((k:ℝ)*u x-b x) ≤ (J*log (index S (u.erase x))+H+C)/(r-log x.val) := by
    rw [le_div_iff₀ (sub_pos.mpr slope)]
    linear_combination e + hi + fh - (k:ℝ)*eq
  rw [Nat.cast_mul]
  have z := mul_le_mul_of_nonneg_right gap (log_nonneg (show 1 ≤ (x.val:ℝ) by
    exact_mod_cast (hs _ x.property).pos))
  linear_combination e + fh + z - (k:ℝ)*eq
