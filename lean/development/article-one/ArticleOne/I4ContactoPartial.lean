import ArticleOne.I4ContactoDivisors
open ArticleI Polynomial
namespace I4Contacto
noncomputable section

theorem periodicTwist {M : ℕ} (hm : 0 < M) (b : K) (hb : b^M = 1) (P : K[X]) :
    (PowerSeries.mk fun n => if n = 0 then 0 else P.eval (n : K) * b^n : Series) ∈
      seedDivisor M := by
  classical
  suffices (PowerSeries.mk fun n => if n = 0 then 0 else P.eval (n : K) * b^n : Series) =
      ∑ j ∈ Finset.range M, b^j • polynomialProgression M j P by
    rw [this]
    exact Submodule.sum_mem _ (fun j _ => (seedDivisor M).smul_mem _
      (polynomialProgressionDivisor hm j P))
  apply PowerSeries.ext
  intro n
  by_cases hn : n = 0
  · simp [hn,polynomialProgression]
  rw [map_sum,Finset.sum_eq_single (n%M)]
  · have e : b^n = b^(n%M) := by
      conv_lhs => rw [← Nat.mod_add_div n M,pow_add,pow_mul,hb,one_pow,mul_one]
    have h : n%M ≡ n [MOD M] := Nat.mod_mod _ _
    simp [polynomialProgression,hn,h,e,mul_comm]
  · intro j hj ne
    have h : ¬ j ≡ n [MOD M] := fun t => ne ((Nat.mod_eq_of_lt (Finset.mem_range.mp hj)).symm.trans t)
    simp [polynomialProgression,h]
  · intro h
    exact (h (Finset.mem_range.mpr (Nat.mod_lt n hm))).elim

def simplePart (b : K) (k : ℕ) : Series :=
  PowerSeries.rescale b (PowerSeries.invOneSubPow K (k+1)).val - 1

theorem simpleDivisor {M : ℕ} (hm : 0 < M) (b : K) (hb : b^M = 1) (k : ℕ) :
    simplePart b k ∈ seedDivisor M := by
  convert periodicTwist hm b hb (weightPolynomial 1 0 k) using 1
  apply PowerSeries.ext
  intro n
  rw [simplePart,map_sub,PowerSeries.coeff_rescale,
    PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose,PowerSeries.coeff_mk,
    PowerSeries.coeff_mk,weightValue (Nat.zero_le n) (one_dvd _) k]
  by_cases hn : n = 0
  · simp [hn]
  · simp [hn,PowerSeries.coeff_one,mul_comm]

def simpleRat (b : K) (k : ℕ) : RatFunc K :=
  1 / emb ((1-C b*X)^(k+1)) - 1
lemma linNZ (b : K) : 1-C b*X ≠ 0 := by
  intro e
  have t := congrArg (eval 0) e
  simp at t

lemma simpleRep (b : K) (k : ℕ) : Represents (simpleRat b k) (simplePart b k) := by
  have one : Represents 1 1 := by simpa using polyRep 1
  apply Represents.sub _ one
  refine ⟨1,_,pow_ne_zero _ (linNZ b),by rw [map_one],?_⟩
  have t := congrArg (PowerSeries.rescale b)
    (Units.inv_val (PowerSeries.invOneSubPow K (k+1)))
  rw [PowerSeries.invOneSubPow_inv_eq_one_sub_pow,map_mul,map_pow,map_sub,map_one,
    PowerSeries.rescale_X] at t
  simpa using t.symm

lemma repScalar (c : K) {F : RatFunc K} {u : Series} (h : Represents F u) :
    Represents (emb (C c)*F) (c • u) := by
  rw [PowerSeries.smul_eq_C_mul]
  simpa using (polyRep (C c)).mul h
