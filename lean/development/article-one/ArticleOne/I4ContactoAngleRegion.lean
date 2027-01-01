import ArticleOne.I4ContactoAngleMerge
open Real
namespace I4Contacto.Angles
noncomputable section
variable {p q : ℕ} {P L x y : ℝ}

def region (w : Witness p q) (P L x y : ℝ) :=
  x ≤ w.i*log p+P ∧ y ≤ w.j*log q+P ∧ |ratio w| * L ≤ exp (x+y)

lemma toCovers (w : Witness p q) (hp : 0 < p) (hq : 0 < q)
    (h : region w P L x y) : covers w (exp x) (exp y) (exp P) L := by
  obtain ⟨a,b,c⟩ := h
  have u := exp_le_exp.mpr a
  have v := exp_le_exp.mpr b
  rw [exp_add,exp_nat_mul,exp_log (by positivity)] at u v
  have pos := w.pos
  rw [ratio,abs_div,abs_of_pos (by positivity : 0 < (w.b:ℝ)),div_mul_eq_mul_div,
    div_le_iff₀ (by positivity),exp_add] at c
  exact ⟨u,v,c⟩

theorem separate (cop : p.Coprime q) (hp : 0 < p) (hq : 0 < q)
    {H : ℕ} (u v : Witness p q) (hu : u.b ≤ H^2) (hv : v.b ≤ H^2)
    (gap : 2*(exp P)^2*((H:ℝ)^2)^2 < L)
    (a : region u P L x y) (b : region v P L x y) : ratio u = ratio v :=
  (ratioEq u v).mpr (disjointWitness cop u v (exp_pos _) (exp_pos _) gap
    (by exact_mod_cast hu) (by exact_mod_cast hv) (toCovers _ hp hq a) (toCovers _ hp hq b))

theorem square {ε : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q) (pl : 0 < L)
    (cost : 2*ε*L ≤ exp (-(2*P))) (u z : Witness p q)
    (eq : ratio u = ratio z) (di : u.i ≤ z.i) (dj : u.j ≤ z.j)
    (bound : |(u.a:ℝ)| ≤ 2*(p:ℝ)^u.i*q^u.j*ε*u.b)
    (a : |x-u.i*log p| ≤ P) (b : |y-u.j*log q| ≤ P) : region z P L x y := by
  rw [abs_le] at a b
  have pa := log_natCast_nonneg p
  have pb := log_natCast_nonneg q
  refine ⟨by linarith [mul_le_mul_of_nonneg_right (Nat.cast_le.mpr di) pa],
    by linarith [mul_le_mul_of_nonneg_right (Nat.cast_le.mpr dj) pb],?_⟩
  have pos := u.pos
  have t : |ratio u| ≤ 2*(p:ℝ)^u.i*q^u.j*ε := by
    rwa [ratio,abs_div,abs_of_pos (by positivity : 0 < (u.b:ℝ)),div_le_iff₀ (by positivity)]
  rw [← eq]
  calc
    _ ≤ 2*(p:ℝ)^u.i*q^u.j*ε*L := mul_le_mul_of_nonneg_right t pl.le
    _ = (p:ℝ)^u.i*q^u.j*(2*ε*L) := by ring
    _ ≤ (p:ℝ)^u.i*q^u.j*exp (-(2*P)) := mul_le_mul_of_nonneg_left cost (by positivity)
    _ = exp (u.i*log p+u.j*log q+ -(2*P)) := by
      rw [exp_add,exp_add,exp_nat_mul,exp_nat_mul,exp_log (by exact_mod_cast hp : 0 < (p:ℝ)),
        exp_log (by exact_mod_cast hq : 0 < (q:ℝ))]
    _ ≤ _ := exp_le_exp.mpr (by linarith)
