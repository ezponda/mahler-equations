import Core.Places183
noncomputable section
namespace II184
open II105 II106 II107 PowerSeries
variable {K : Type} [Field K] [CharZero K] [Algebra K ℂ]

def InClass (D : Finset ℕ) (f : PowerSeries K) : Prop :=
  (∀ d ∈ D, 2 ≤ d) ∧ coeff 0 f = 0 ∧
  ∃ (P Q : Polynomial K) (A : ℕ → Polynomial K), P.eval 0 = 0 ∧
    (∀ z : ℂ, ‖z‖ < 1 → Q.eval₂ (algebraMap K ℂ) z ≠ 0) ∧
    Q.toPowerSeries * f = P.toPowerSeries + Q.toPowerSeries *
      ∑ d ∈ D, (A d).toPowerSeries * (if h : d ≠ 0 then expand d h f else 0)

omit [CharZero K] [Algebra K ℂ] in
theorem expPoly (n : ℕ) (hn : n ≠ 0) (p : Polynomial K) :
    expand n hn p.toPowerSeries = (Polynomial.expand K n p).toPowerSeries := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [hp,hq]
  | monomial i c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial]
    simp [expand_X,expand_C]

variable {q l : ℕ} [Fact l.Prime] {I : Type} {G : I → Type}
set_option maxHeartbeats 800000 in
theorem inClass (t : Data l q I G) (i : I) (g : G i) (x : K × K)
    (f : Germ K) (sol : solves t i x g f) (hq : 2 ≤ q) (n : ℕ) (hn : 0 < n)
    {D : Finset ℕ} (hD : ∀ d ∈ D, 2 ≤ d) (sub : ∀ d ∈ alphabet t i, q*d ∈ D) :
    InClass D (expand n hn.ne' (hassePair 0 0 f)) := by
  let S := (alphabet t i).image (q * ·)
  let A := fun m => if m ∈ S then Polynomial.expand K n (weight t i x (m/q)) else 0
  let P := liftP K (t.p i g)
  let Q := liftP K ((1-Polynomial.X^(t.a i g))^(t.b i g))
  refine ⟨hD,?_,Polynomial.expand K n P,Polynomial.expand K n Q,A,?_,?_,?_⟩
  · simpa [coeff_zero_eq_constantCoeff] using sol.1 0 0
  · rw [Polynomial.expand_eval,zero_pow hn.ne',← Polynomial.coeff_zero_eq_eval_zero]
    unfold P liftP
    rw [Polynomial.coeff_map,Polynomial.coeff_zero_eq_eval_zero,((t.ok i).2.2.2.2 g).2.1,map_zero]
  · intro z hz
    have ha := ((t.ok i).2.2.2.2 g).2.2.1
    have ne : (z^n)^(t.a i g) ≠ 1 := by
      intro e
      have h := pow_lt_one₀ (pow_nonneg (norm_nonneg z) n) (pow_lt_one₀ (norm_nonneg _) hz hn.ne') ha.ne'
      rw [← norm_pow,← norm_pow,e,norm_one] at h
      exact h.false
    simpa [Q,liftP,Polynomial.expand_X,Polynomial.eval₂_pow] using
      pow_ne_zero (t.b i g) (sub_ne_zero.mpr (Ne.symm ne))
  · let F := hassePair 0 0 f
    let B := fun d => (A d).toPowerSeries * (if h : d ≠ 0 then expand d h (expand n hn.ne' F) else 0)
    have ss : S ⊆ D := Finset.image_subset_iff.mpr sub
    have eq : ∑ d ∈ S, B d = ∑ d ∈ D, B d := by
      apply Finset.sum_subset ss
      intro d _ hd
      simp [B,A,hd]
    have inj : Function.Injective (q * · : ℕ → ℕ) := fun _ _ e => Nat.eq_of_mul_eq_mul_left (by omega) e
    have row : expand n hn.ne' F = expand n hn.ne' (input t K i g) + ∑ d ∈ D, B d := by
      rw [← eq,show S = _ from rfl,Finset.sum_image inj.injOn]
      unfold F
      rw [pairEq t i x g f sol,map_add,map_sum]
      simp only [and_self,ite_true]
      congr 1
      refine Finset.sum_congr rfl fun d hd => ?_
      have big := letter t i hq d hd
      have nz : q*d ≠ 0 := by omega
      have mem : q*d ∈ S := Finset.mem_image_of_mem _ hd
      simp only [pairBranch,Nat.not_lt_zero,and_false,ite_false,add_zero,II106.subst,
        dite_eq_left nz,hasse_expandParameters,map_mul,expPoly,B,A,ite_eq_left mem,
        Nat.mul_div_cancel_left d (show 0 < q by omega),F]
      rw [← expand_mul,← expand_mul]
      congr 3
      exact Nat.mul_comm _ _
    have e : Q.toPowerSeries * input t K i g = P.toPowerSeries := by
      rw [input,← mul_assoc,PowerSeries.mul_inv_cancel _ (by rw [show constantCoeff Q.toPowerSeries = 1 from denom t i g];exact one_ne_zero),one_mul]
    have e' := congrArg (expand n hn.ne') e
    rw [map_mul,expPoly,expPoly] at e'
    change _ * expand n hn.ne' F = _ + _ * ∑ d ∈ D, B d
    rw [row,mul_add,e']
end II184
