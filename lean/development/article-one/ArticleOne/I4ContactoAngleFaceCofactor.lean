import ArticleOne.I4ContactoAngleFaceSupply
open Real Finset
open scoped Classical
namespace I4Contacto.Angles
noncomputable section

/-- The bounded cofactor condition (i) produces the first edge alternative
at each real scale above the cutoff. -/
theorem cofactorEdge {p q t M s P m e : ℕ} (hp : p.Prime) (hq : q.Prime)
    (ht : 0 < t) (pM : 1 ≤ M) (D : Finset ℕ) {loss : ℝ}
    (cut : faceHeight q m M P e/(M:ℝ)^s ≤ (t:ℝ))
    (cofactor : (t:ℝ) ≤ (p:ℝ)^t.factorization p*(q:ℝ)^t.factorization q*exp loss) :
    edgeDivisor p q m D (((P+s:ℕ):ℝ)*log M+loss) t := by
  let u := t.factorization p
  let v := t.factorization q
  refine Or.inl ⟨u,v,(hp.pow_dvd_iff_le_factorization ht.ne').mpr le_rfl,
    (hq.pow_dvd_iff_le_factorization ht.ne').mpr le_rfl,?_⟩
  have pm : 0 < M := by omega
  have qm := faceHeightPos hq.pos pm (m:=m) (P:=P) (e:=e)
  have a := log_le_log (div_pos qm (by positivity)) cut
  have b := log_le_log (show (0:ℝ) < t by positivity) cofactor
  rw [log_div qm.ne' (by positivity),log_pow,faceHeightLog hq.pos pm] at a
  have pp : (0:ℝ) < p := Nat.cast_pos.mpr hp.pos
  have pq : (0:ℝ) < q := Nat.cast_pos.mpr hq.pos
  rw [log_mul (by positivity) (exp_pos loss).ne',log_mul (by positivity) (by positivity),
    log_pow,log_pow,log_exp] at b
  push_cast
  have z : 0 ≤ (e:ℝ)*log M :=
    mul_nonneg (Nat.cast_nonneg _) (log_nonneg (by exact_mod_cast pM))
  dsimp only [u,v]
  nlinarith only [a,b,z]

theorem dominantEdge {p q t m : ℕ} (hp : p.Prime) (ht : 0 < t)
    (D : Finset ℕ) {loss bound : ℝ} (top : ∀ a ∈ D, (a:ℝ)*log p ≤ bound)
    (large : bound ≤ (t.factorization p:ℝ)*log p) :
    edgeDivisor p q m D loss t := by
  refine Or.inr fun a ha => (hp.pow_dvd_iff_le_factorization ht.ne').mpr ?_
  have pp : 0 < log (p:ℝ) := log_pos (by exact_mod_cast hp.one_lt)
  exact_mod_cast (le_of_mul_le_mul_right ((top a ha).trans large) pp)
