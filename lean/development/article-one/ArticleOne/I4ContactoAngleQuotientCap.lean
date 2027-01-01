import ArticleOne.I4ContactoAngleRayHeight
open ArticleI Real Finset
open scoped Classical
namespace I4Contacto.Angles
variable {S : Alphabet}

theorem quotientUpper (hs : PrimeSet S) (a : Expn S) (base : 1 < index S a)
    {X M : ℝ} (px : 1 ≤ X) (pM : 1 ≤ M) (e : ℕ) :
    (index S (powerQuotient a X M e):ℝ) ≤ index S a*M^e := by
  let b := index S a
  let L := log b
  have pL : 0 < L := log_pos (by exact_mod_cast base)
  have pb : 0 < (b:ℝ) := by exact_mod_cast indexPos hs a
  let u := log X/L
  let v := log (X*M^e)/L
  have pu : 0 ≤ u := div_nonneg (log_nonneg px) pL.le
  have uv : u ≤ v := by
    exact div_le_div_of_nonneg_right
      (log_le_log (by linarith : 0 < X) (le_mul_of_one_le_right (by linarith) (one_le_pow₀ pM))) pL.le
  have df : ⌊u⌋₊ ≤ ⌊v⌋₊ := Nat.floor_mono uv
  have hg : ((⌊v⌋₊-⌊u⌋₊:ℕ):ℝ) ≤ e*log M/L+1 := by
    have d : v-u = e*log M/L := by
      unfold v u
      rw [log_mul (by linarith : X ≠ 0) (pow_ne_zero _ (by linarith : M ≠ 0)),log_pow]
      ring
    rw [Nat.cast_sub df]
    linarith [Nat.floor_le (pu.trans uv),Nat.lt_floor_add_one u]
  have h := mul_le_mul_of_nonneg_right hg pL.le
  rw [add_mul,div_mul_cancel₀ _ pL.ne',one_mul] at h
  have q := exp_le_exp.mpr h
  rw [exp_nat_mul,exp_add,exp_nat_mul,exp_log (by linarith : 0 < M),show L=log (b:ℝ) from rfl,exp_log pb] at q
  rw [powerQuotient,indexNsmul,Nat.cast_pow,mul_comm (b:ℝ)]
  exact q

theorem quotientNatCap (hs : PrimeSet S) (a : Expn S) (base : 1 < index S a)
    {X : ℝ} {M e E : ℕ} (px : 1 ≤ X) (pm : 1 ≤ M) (pb : index S a ≤ M) (le : e ≤ E) :
    index S (powerQuotient a X M e) ≤ M^(E+1) := by
  have l := quotientUpper hs a base px (by exact_mod_cast pm : 1 ≤ (M:ℝ)) e
  have u : index S (powerQuotient a X M e) ≤ index S a*M^e := by exact_mod_cast l
  exact u.trans ((Nat.mul_le_mul pb (Nat.pow_le_pow_right (by omega) le)).trans_eq (by rw [pow_succ']))
