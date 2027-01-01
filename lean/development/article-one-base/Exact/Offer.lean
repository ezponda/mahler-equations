import Exact.Dominance
import Exact.Transfer

/-! Integer polynomial candidates before the choice of a first coefficient. -/
noncomputable section
namespace ArticleI
open MvPolynomial Finset
variable {ι : Type} {E : List ℤ} {s : Constants} {L m d k : ℕ}

inductive SmallTerm (E : List ℤ) (L : ℕ) : ℕ → MvPolynomial (Option ι) K → Prop where
  | start (d j : ℕ) (c : ℤ) (hj : (j:ℤ) ∈ E) (size : c.natAbs ≤ 2^L) :
      SmallTerm E L d (C (c:K)*X none^j)
  | step {P d} (h : SmallTerm E L d P) (i : ι) : SmallTerm E L (d+1) (P*X (some i))

def Offer (E : List ℤ) (L m d : ℕ) (P : MvPolynomial (Option ι) K) :=
  ∃ n : ℕ, n ≤ 2^m ∧ ∃ F : Fin n → MvPolynomial (Option ι) K,
    (∀ i, SmallTerm E L d (F i)) ∧ P = ∑ i, F i

theorem weightInteger (c : ℤ) (hc : c.natAbs ≤ 2^L) : Weight s L (c:K) := by
  have v := weightNat (s:=s) hc
  rw [← Int.cast_natCast,Int.natCast_natAbs] at v
  rcases le_total 0 c with h|h
  · rwa [abs_of_nonneg h] at v
  · rw [abs_of_nonpos h,Int.cast_neg] at v
    simpa only [neg_neg] using Weight.neg v

theorem termCost {f τ : ι → Series}
    (h : ∀ i t n, n < 2^t → Weight s (k*t) (PowerSeries.coeff n (f i-τ i)))
    {P : MvPolynomial (Option ι) K} (p : SmallTerm E L d P) :
    Costed s L (d*(k+1)) (aeval (formalInputs f τ) P) := by
  induction p with
  | start d j c _ size =>
    intro t n _
    rw [map_mul,map_pow,aeval_X,aeval_C,formalInputs]
    change Weight _ _ (PowerSeries.coeff n (PowerSeries.C (c:K)*PowerSeries.X^j))
    rw [PowerSeries.coeff_C_mul,PowerSeries.coeff_X_pow]
    split
    · rw [mul_one];exact .raise (weightInteger c size) (Nat.le_add_right _ _)
    · rw [mul_zero];exact .zero _
  | @step P d p i ih =>
    intro t n hn
    rw [map_mul,aeval_X,formalInputs,PowerSeries.coeff_mul]
    rw [show L+(d+1)*(k+1)*t = (L+d*(k+1)*t+k*t)+t by ring]
    apply Weight.sum
    · simpa using (show n+1 ≤ 2^t from hn)
    intro a ha
    have e : a.1+a.2 = n := mem_antidiagonal.mp ha
    exact .mul (ih t _ (by omega)) (h i t _ (by omega))

theorem offerCost {f τ : ι → Series}
    (h : ∀ i t n, n < 2^t → Weight s (k*t) (PowerSeries.coeff n (f i-τ i)))
    {P : MvPolynomial (Option ι) K} (p : Offer E L m d P) :
    Costed s (L+m) (d*(k+1)) (aeval (formalInputs f τ) P) := by
  obtain ⟨l,len,F,hf,rfl⟩ := p
  intro t n hn
  rw [map_sum,map_sum,add_right_comm]
  exact Weight.sum _ _ (by simpa using len : (univ : Finset (Fin l)).card ≤ 2^m)
    (fun i _ => termCost h (hf i) t n hn)

theorem familyGrowth [Fintype ι] {S : Alphabet} {f : ι → Series} (hs : PrimeSet S)
    (hf : ∀ i, SolutionOn S (f i)) (a : ∀ i, PrefixData S (f i)) :
    ∃ (s : Constants) (k : ℕ), ∀ H W, 0 < W → ∀ i t n, n < 2^t →
      Weight s (k*t) (PowerSeries.coeff n (f i - prefixAt hs (a i) H W)) := by
  classical
  choose u l h using fun i => growthTails (hf i) (a i)
  refine ⟨univ.biUnion u,univ.sup l,?_⟩
  intro H W hw i t n hn
  have sub : u i ⊆ univ.biUnion u := subset_biUnion_of_mem u (mem_univ i)
  exact .raise (weightExtend sub (h i H W hw t n hn))
    (Nat.mul_le_mul_right _ (le_sup (mem_univ i)))
end ArticleI
