import ArticleOne.I4ContactoAngleScoreGrid
open Real Finset
open scoped Classical
namespace I4Contacto.Angles
noncomputable section

def distanceMean (N : ℕ) (x : ℝ) : ℝ :=
  (∑ a ∈ range N, circleDistance (((a+1:ℕ):ℝ)*x))/N

theorem rationalDistanceBlock (r : ℚ) (x y ε : ℝ) (_pε : 0 ≤ ε)
    (close : |x-(r:ℝ)| ≤ ε/(r.den:ℝ)) :
    |∑ i : Fin r.den, (circleDistance (y+(i.val:ℝ)*x)-1/4)| ≤ r.den*ε+1 := by
  let q := r.den
  let f (i : Fin q) := circleDistance (y+(i.val:ℝ)*x)
  let g (i : Fin q) := circleDistance (y+(i.val:ℝ)*(r:ℝ))
  have p : 0 < (q:ℝ) := Nat.cast_pos.mpr r.pos
  have point (i : Fin q) : |f i-g i| ≤ ε := by
    refine (circleDistance_lipschitz _ _).trans ?_
    have e : y+(i.val:ℝ)*x-(y+(i.val:ℝ)*(r:ℝ)) = (i.val:ℝ)*(x-(r:ℝ)) := by ring
    rw [e,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
    refine (mul_le_mul (Nat.cast_le.mpr i.isLt.le) close (abs_nonneg _) p.le).trans_eq ?_
    change (r.den:ℝ)*(ε/(r.den:ℝ)) = ε
    field_simp [p.ne']
  have err : |(∑ i, f i)-(∑ i, g i)| ≤ q*ε := by
    rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ => point i).trans_eq ?_)
    simp [q,nsmul_eq_mul]
  have bal : |(∑ i, g i)-(q:ℝ)/4| ≤ 1 := distanceRational_balance r y
  change |∑ i : Fin q, (f i-1/4)| ≤ q*ε+1
  rw [sum_sub_distrib,show (∑ _ : Fin q, (1/4:ℝ))=(q:ℝ)/4 by simp [nsmul_eq_mul,div_eq_mul_inv]]
  have eq : (∑ i, f i)-(q:ℝ)/4 = ((∑ i, f i)-(∑ i, g i))+((∑ i, g i)-(q:ℝ)/4) := by ring
  rw [eq]
  exact (abs_add_le ..).trans (add_le_add err bal)

theorem sum_range_blocks {R : Type} [AddCommMonoid R] (f : ℕ → R) (b q : ℕ) :
    (∑ i ∈ range (b*q), f i) = ∑ k ∈ range b, ∑ i ∈ range q, f (k*q+i) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Nat.succ_mul,sum_range_add,ih,sum_range_succ]

theorem distanceMean_blocks {N : ℕ} (pN : 0 < N) (r : ℚ) {x ε : ℝ}
    (pε : 0 ≤ ε) (close : |x-(r:ℝ)| ≤ ε/(r.den:ℝ)) :
    |distanceMean N x-1/4| ≤ ε+1/(r.den:ℝ)+(r.den:ℝ)/N := by
  let q := r.den
  let b := N/q
  let s := N%q
  let F (i : ℕ) := circleDistance (((i+1:ℕ):ℝ)*x)-1/4
  have pn : (0:ℝ) < N := Nat.cast_pos.mpr pN
  have pq : (0:ℝ) < q := Nat.cast_pos.mpr r.pos
  have e : b*q+s = N := by simpa [b,s,Nat.add_comm,Nat.mul_comm] using Nat.mod_add_div N q
  have decomp : (∑ i ∈ range N, F i) =
      (∑ k ∈ range b, ∑ i ∈ range q, F (k*q+i)) + ∑ i ∈ range s, F (b*q+i) := by
    calc
      _ = ∑ i ∈ range (b*q+s), F i := by rw [e]
      _ = _ := by rw [sum_range_add,sum_range_blocks]
  have block (j : ℕ) : |∑ i ∈ range q, F (j*q+i)| ≤ q*ε+1 := by
    let y := ((j*q+1:ℕ):ℝ)*x
    have h := rationalDistanceBlock r x y ε pε close
    rw [Fin.sum_univ_eq_sum_range (fun i => circleDistance (y+(i:ℝ)*x)-1/4) q] at h
    convert h using 2
    apply sum_congr rfl
    intro i _
    unfold F y
    push_cast
    congr 2
    ring
  have blockTotal : |∑ k ∈ range b, ∑ i ∈ range q, F (k*q+i)| ≤ b*(q*ε+1) :=
    (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun k _ => block k).trans_eq (by rw [sum_const,card_range,nsmul_eq_mul]))
  have rem : |∑ i ∈ range s, F (b*q+i)| ≤ q := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g:=fun _ => (1:ℝ)) fun i _ => ?_).trans ?_)
    · unfold F
      rw [abs_le]
      have z : 0 ≤ circleDistance (((b*q+i+1:ℕ):ℝ)*x) := abs_nonneg _
      exact ⟨by linarith,by linarith [circleDistance_le_half (((b*q+i+1:ℕ):ℝ)*x)]⟩
    · simp only [sum_const,card_range,nsmul_eq_mul,mul_one]
      exact_mod_cast (Nat.mod_lt N r.pos).le
  have bound : |∑ i ∈ range N, F i| ≤ b*(q*ε+1)+q := by
    rw [decomp]
    exact (abs_add_le ..).trans (add_le_add blockTotal rem)
  have read : distanceMean N x-1/4 = (∑ i ∈ range N, F i)/(N:ℝ) := by
    unfold F distanceMean
    rw [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul]
    field_simp [pn.ne']
    simp only [mul_comm x]
    ring
  rw [read,abs_div,abs_of_pos pn]
  refine (div_le_div_of_nonneg_right bound pn.le).trans ?_
  apply (div_le_iff₀ pn).mpr
  have t : (b:ℝ)*q ≤ N := by exact_mod_cast (show b*q ≤ N by omega)
  have bb : (b:ℝ) ≤ N/(q:ℝ) := (le_div_iff₀ pq).mpr t
  have t' := mul_le_mul_of_nonneg_right t pε
  nlinarith only [t',bb,show ((q:ℝ)/N)*(N:ℝ) = q by field_simp [pn.ne'],
    show (1/(q:ℝ))*(N:ℝ) = N/(q:ℝ) by ring]

theorem scoreDistanceMean {M : ℕ} (pM : 2 ≤ M) {x : ℝ}
    (gap : ∀ a : ℕ, 0 < a → a ≤ M → 1/(M:ℝ)^40 < circleDistance (a*x)) :
    |distanceMean (M^44) x-1/4| ≤ 3/(M:ℝ) := by
  have p : 0 < (M:ℝ) := by exact_mod_cast (show 0 < M by omega)
  have o : 1 ≤ (M:ℝ) := by exact_mod_cast (show 1 ≤ M by omega)
  obtain ⟨r,lo,hi,close⟩ := scoreDirichlet pM gap
  rw [← div_div] at close
  have b := distanceMean_blocks (N:=M^44) (Nat.pow_pos (by omega)) r (by positivity) close
  refine b.trans ?_
  push_cast
  have l : 1/(M:ℝ)^42 ≤ 1/(M:ℝ) := by
    exact one_div_le_one_div_of_le p (by
      have z := pow_le_pow_right₀ o (show 1 ≤ 42 by decide)
      simpa only [pow_one] using z)
  have m : 1/(r.den:ℝ) ≤ 1/(M:ℝ) := one_div_le_one_div_of_le p (by exact_mod_cast lo.le)
  have u : (r.den:ℝ)/(M:ℝ)^44 ≤ 1/(M:ℝ) := by
    have le : (r.den:ℝ) ≤ (M:ℝ)^42 := by exact_mod_cast hi
    refine (div_le_div_of_nonneg_right le (by positivity)).trans ?_
    have eq : (M:ℝ)^42/(M:ℝ)^44 = 1/(M:ℝ)^2 := by
      rw [show (44:ℕ)=42+2 by decide,pow_add]
      field_simp [p.ne']
    rw [eq]
    exact one_div_le_one_div_of_le p (by simpa only [pow_one] using pow_le_pow_right₀ o (show 1 ≤ 2 by decide))
  exact (add_le_add (add_le_add l m) u).trans_eq (by ring)
