import ArticleOne.I4DispersaPower
import ArticleOne.I4DispersaSeries
noncomputable section
namespace I4Dispersa
open Finset
open ArticleI Real
variable {S : Alphabet} {U L R M W : ℝ} {p H b d C : ℕ}

def star (C : ℕ) (L : ℝ) := ((C : ℝ)+6)*log L

theorem numerical (hs : PrimeSet S) (hp : p.Prime) (lt : d < p) (hh : 0 < H)
    (hm : 0 ≤ M) (hM : ∀ i, Real.log (primes S i) ≤ M)
    (hl : 1 ≤ L) (hr : 0 < R) (size : R ≤ L) (small : (b : ℝ)*(R*p) ≤ L)
    (low : (S.card : ℝ)*b*M < U)
    (start : (S.card : ℝ)*L*M ≤ U*R)
    (len : L*(saving d * ((S.card : ℝ)*b*M)) ≤ (L-U)*R)
    (width : W*(R*p)^(C+1) ≤ L)
    (lo : Real.log H-U+star C L ≤ W) (mid : 2*star C L ≤ W)
    (sep : 2*((d : ℝ)+1) ≤ L^6)
    (topH : 4*(H : ℝ) ≤ exp L) (topD : 8*(d : ℝ) ≤ exp (star C L))
    (dl : star C L ≤ L) :
    ∃ n : ℕ, ∃ s : Numerical S p n H b d U L,
      s.A = L^C ∧ s.T = L/(↑(p^n : ℕ) : ℝ) ∧ s.δ = 1/s.T^C ∧ s.D = star C L ∧
      (↑(p^n : ℕ) : ℝ)*R ≤ L ∧ L < (↑(p^n : ℕ) : ℝ)*(R*p) := by
  obtain ⟨n,qlo,qhi⟩ := choosePower hp hr size
  let q : ℝ := ↑(p^n : ℕ)
  have hq : 0 < q := by unfold q; exact_mod_cast pow_pos hp.pos n
  have pos := hp.pos
  have lp : 0 < L := by linarith
  have big : b < p^n := by
    have e : (b : ℝ) < q := lt_of_mul_lt_mul_right (small.trans_lt qhi) (by positivity)
    unfold q at e
    exact_mod_cast e
  have begin' : (S.card : ℝ)*q*M ≤ U := by
    apply le_of_mul_le_mul_right _ hr
    calc
      _ = S.card*(q*R)*M := by ring
      _ ≤ S.card*L*M := by gcongr
      _ ≤ _ := start
  have length : U + q*(saving d * ((S.card : ℝ)*b*M)) ≤ L := by
    apply le_of_mul_le_mul_right _ hr
    have aux := mul_le_mul_of_nonneg_right qlo
      (by positivity : 0 ≤ saving d * ((S.card : ℝ)*b*M))
    change q*R*_ ≤ _ at aux
    nlinarith only [aux,len]
  have wide := powerWidth hq lp (by positivity : 0 < R*p) qhi width
  have hd : 0 ≤ star C L := mul_nonneg (by positivity) (Real.log_nonneg hl)
  refine ⟨n,⟨hs,hp,lt,hh,big,M,hm,hM,low,begin',length,star C L,hd,
    L/q,1/(L/q)^C,L^C,one_le_pow₀ hl,?_,lo.trans_lt wide,mid.trans_lt wide,
    separationCost hl sep,topCost topH topD dl⟩,rfl,rfl,rfl,rfl,qlo,qhi⟩
  change L ≤ q*(L/q)
  rw [mul_div_cancel₀ _ hq.ne']
end I4Dispersa
