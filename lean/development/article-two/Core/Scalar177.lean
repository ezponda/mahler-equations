import Core.Solution
noncomputable section
namespace II177
open II105 II106 II107 PowerSeries
variable {K : Type} [Field K] [CharZero K]

def scalar (q l b : ℕ) (hq : 2 ≤ q) [hp : Fact l.Prime] (A B : Polynomial K) (f : PowerSeries K) :=
  coeff 0 f = 0 ∧ f = X * ((1-X)^b)⁻¹ + (A.toPowerSeries * expand q (by omega) f +
    B.toPowerSeries * expand (q*l) (Nat.mul_ne_zero (by omega) hp.out.ne_zero) f)

omit [CharZero K] in
theorem scalar_unique (q l b : ℕ) (hq : 2 ≤ q) [hp : Fact l.Prime] (A B : Polynomial K)
    (f g : PowerSeries K) (hf : scalar q l b hq A B f) (hg : scalar q l b hq A B g) : f = g := by
  apply PowerSeries.ext
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hz : n = 0
    · rw [hz,hf.1,hg.1]
    have step (P : Polynomial K) (m : ℕ) (hm : 1 < m) :
        coeff n (P.toPowerSeries * expand m (by omega) f) =
        coeff n (P.toPowerSeries * expand m (by omega) g) := by
      rw [coeff_mul,coeff_mul]
      apply Finset.sum_congr rfl
      intro a ha
      have e := Finset.mem_antidiagonal.mp ha
      have h : a.2 / m < n := by
        rw [Nat.div_lt_iff_lt_mul (by omega)]
        exact lt_of_le_of_lt (by omega : a.2 ≤ n) (lt_mul_of_one_lt_right (Nat.pos_of_ne_zero hz) hm)
      rw [coeff_expand,coeff_expand,ih _ h]
    rw [hf.2,hg.2,map_add,map_add,map_add,map_add,step A q hq,
      step B (q*l) (lt_of_lt_of_le hq (Nat.le_mul_of_pos_right _ hp.out.pos))]

variable {q l : ℕ} [hp : Fact l.Prime] {I : Type} {G : I → Type}
    (t : Data l q I G) (i : I) (g : G i) (x : K × K) (hq : 2 ≤ q)
    (more : t.more i = ∅) (p : t.p i g = Polynomial.X) (a : t.a i g = 1)

private theorem pairBranch (d : ℕ) :
    hassePair 0 0 (branch t i x d) = (weight t i x d).toPowerSeries := by
  by_cases h : d = 1
  · simp [branch,h,hassePair,coeff_zero_eq_constantCoeff]
  by_cases e : d = l <;> simp [branch,h,e,hp.out.ne_one,hassePair,coeff_zero_eq_constantCoeff]

include more p a in
theorem ofSolves (F : Germ K) (sol : solves t i x g F) :
    scalar q l (t.b i g) hq (weight t i x 1) (weight t i x l) (hassePair 0 0 F) := by
  refine ⟨sol.1 0 0,?_⟩
  have E := congrArg (hassePair 0 0) ((II107.fixed t i x g F).mp sol).2
  have n : 1 ∉ ({l} : Finset ℕ) := by simp [hp.out.ne_one.symm]
  have add (A B : Germ K) : hassePair 0 0 (A+B) = hassePair 0 0 A + hassePair 0 0 B := by
    simp [hassePair]
  have mul (A B : Germ K) : hassePair 0 0 (A*B) = hassePair 0 0 A * hassePair 0 0 B := by
    simp [hassePair,coeff_zero_eq_constantCoeff]
  have source : hassePair 0 0 (liftZ (input t K i g)) =
      X * ((1-X)^(t.b i g))⁻¹ := by
    simp [hassePair,liftZ,input,liftP,a,p,mul_comm]
  have h1 : q ≠ 0 := by omega
  have h2 := Nat.mul_ne_zero h1 hp.out.ne_zero
  rw [op,alphabet,more,Finset.insert_empty,Finset.sum_insert n,Finset.sum_singleton,add,add,mul,mul,
    pairBranch,pairBranch,source,mul_one,II106.subst,II106.subst,dite_eq_left h1,
    dite_eq_left h2,hasse_expandParameters,hasse_expandParameters] at E
  exact E

include more p a in
theorem unique :
    ∃! f, scalar q l (t.b i g) hq (weight t i x 1) (weight t i x l) f := by
  obtain ⟨F,hF,_⟩ := II107.unique t i x g hq
  have H := ofSolves t i g x hq more p a F hF
  exact ⟨_,H,fun y hy => scalar_unique _ _ _ _ _ _ _ _ hy H⟩
end II177
