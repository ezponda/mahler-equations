import ArticleOne.I4ContactoGrowth
open ArticleI MvPolynomial Finset Real Filter
open scoped Classical
namespace I4Contacto
noncomputable section
variable {S : Alphabet} {L : Labels} {ι Y : Type}
theorem growthUpper (hs : PrimeSet S) (x : S) (u : Expn S) {r t : ℝ}
    (wu : logWeight hs x r u = 0) (px : 0 < u x) (lt : t < r)
    {f : ι → Series} {y : Y → Series} (fast : Growth x.val r f) (slow : Growth x.val t y) :
    upperClearing x.val (u x) (index S u) y f := by
  obtain ⟨c,h⟩ := fast
  obtain ⟨d,k⟩ := slow
  have p := indexPos hs u
  change log (index S u)-u x*r = 0 at wu
  have eq (n : ℕ) : exp r ^ (n*u x) = (index S u:ℝ)^n := by
    rw [Nat.mul_comm,pow_mul,← exp_nat_mul,← sub_eq_zero.mp wu,exp_log (by positivity)]
  refine ⟨c,?_⟩
  intro A
  obtain ⟨N,b⟩ := eventually_atTop.1 ((tendsto_pow_atTop_atTop_of_one_lt
    (one_lt_exp_iff.mpr (sub_pos.mpr lt))).eventually (eventually_ge_atTop ((A:ℝ)*d)))
  refine ⟨N,?_⟩
  intro n hn g prim
  have ge : g^(x.val^(n*u x)) = 1 := by
    apply Subtype.ext
    apply Units.ext
    change ((g.val^(x.val^(n*u x)) : Kˣ) : K) = 1
    rw [Units.val_pow_eq_pow_val]
    exact prim.pow_eq_one
  obtain ⟨s,D,bd,cl⟩ := k _ g ge
  obtain ⟨v,E,bv,ce⟩ := h _ g ge
  rw [eq] at bv
  refine ⟨D,E,s,?_,cl,clearsRaise ce (by exact_mod_cast bv)⟩
  have l := b (n*u x) (hn.trans (Nat.le_mul_of_pos_right _ px))
  change (A:ℝ)*d ≤ exp (r-t)^(n*u x) at l
  rw [exp_sub,div_pow,eq,le_div_iff₀ (by positivity),mul_assoc] at l
  exact_mod_cast (mul_le_mul_of_nonneg_left bd (Nat.cast_nonneg A)).trans l

theorem slowRay (hs : PrimeSet S) (x : S) (D : MvPolynomial S K) {r : ℝ}
    (slope : log x.val < r) (slow : Slow x (logWeight hs x r) D) :
    ∃ (u : Expn S) (t : ℝ), 0 < u x ∧ 0 < t ∧ t < r ∧ logWeight hs x t u = 0 ∧
      ∀ b ∈ D.support, logWeight hs x t b ≤ 0 := by
  let e := Finsupp.single x 1
  let T := insert e (D.support.erase 0)
  let a := fun b : Expn S => log (index S b) / b x
  have ex : e x = 1 := Finsupp.single_eq_same
  have ae : a e = log x.val := by
    unfold a
    rw [ex,Nat.cast_one,div_one,index,prod_eq_single x,ex,pow_one]
    · intro j _ ne
      rw [show e j = 0 from Finsupp.single_eq_of_ne ne,pow_zero]
    · simp
  have h (b) (hb : b ∈ T) : 0 < b x ∧ a b < r := by
    rcases mem_insert.mp hb with rfl|m
    · exact ⟨by rw [ex]; omega,ae.trans_lt slope⟩
    obtain ⟨ne,s⟩ := mem_erase.mp m
    have pb := (sectionPositive x slow.1).2 b s ne
    refine ⟨pb,(div_lt_iff₀ (by positivity : (0:ℝ)<b x)).mpr ?_⟩
    rw [mul_comm]
    exact sub_neg.mp (slow.2 b s ne)
  have he : e ∈ T := mem_insert_self _ _
  obtain ⟨u,hu,maxi⟩ := exists_max_image T a ⟨_,he⟩
  obtain ⟨pu,lt⟩ := h u hu
  have pp := (hs _ x.property).one_lt
  refine ⟨u,a u,pu,(log_pos (by exact_mod_cast pp : (1:ℝ)<x.val)).trans_le
    (ae.symm.trans_le (maxi e he)),lt,?_,?_⟩
  · change log (index S u) - u x*a u = 0
    unfold a
    rw [mul_div_cancel₀ _ (by positivity : (u x:ℝ) ≠ 0),sub_self]
  intro b hb
  by_cases z : b = 0
  · simp [z]
  have m : b ∈ T := mem_insert_of_mem (mem_erase.mpr ⟨z,hb⟩)
  have pb := (h b m).1
  change log (index S b)-b x*a u ≤ 0
  rw [sub_nonpos,mul_comm]
  exact (div_le_iff₀ (by positivity : (0:ℝ)<b x)).mp (maxi b m)
