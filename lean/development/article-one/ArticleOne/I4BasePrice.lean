import ArticleOne.I4BaseAuxCost
import ArticleOne.I4BaseSectionCost
import ArticleOne.I4BaseLiouville
noncomputable section
namespace I4Base.First
open ArticleI I4Dispersa I4Base.Reduction Finset Real
open scoped Classical
variable {K J I : Type} [Field K] [NumberField K] [Fintype J] [Fintype I] {S : Alphabet}
    {B : J → MvPowerSeries S K} {m d H q : ℕ}

def overhead (C : ℝ) (H R q N : ℕ) :=
  q * ((depth N:ℝ)*C+log (N+1:ℝ)) + (log (H+1:ℝ)+R*log (q+1:ℝ))

theorem overheadPos {C : ℝ} (cp : 0 ≤ C) (H R q N : ℕ) : 0 ≤ overhead C H R q N := by
  have x (n : ℕ) := log_nonneg (show (1:ℝ) ≤ n+1 by simp)
  exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) (add_nonneg
    (mul_nonneg (Nat.cast_nonneg _) cp) (x N))) (add_nonneg (x H) (mul_nonneg (Nat.cast_nonneg _) (x q)))

def Prices (C : ℝ) (a : ℕ) (B : J → MvPowerSeries S K) :=
  ∀ (N : ℕ), ((a^depth N:ℕ):ℝ) ≤ exp (depth N*C) ∧
    ∀ {m d} (P : SectionBasis B m d) (U : ℝ) i,
      Budget N (a^depth N) (depth N*C) 1 (column P U i)

theorem prices (w : Model B) (hs : PrimeSet S) :
    ∃ (a : ℕ) (C : ℝ), 0 < a ∧ 0 ≤ C ∧ Prices C a B := sectionCost w hs

theorem finiteCost {C E U : ℝ} {a : ℕ} (cp : 0 ≤ C) (v : Prices C a B) (N : ℕ)
    (P : SectionBasis B m d) (t : I → ℕ) (e : I → Fin P.R →₀ ℕ) (z : I → ℤ)
    (inj : Function.Injective fun j => (t j,e j)) (bounds : ∀ j, t j ≤ H ∧ (e j).degree ≤ q)
    (small : ∀ j, |(z j:ℝ)| ≤ exp E) :
    (((a^depth N)^q:ℕ):ℝ) ≤ exp (overhead C H P.R q N) ∧
    ∀ n ≤ N, IntegralHouse ((((a^depth N)^q:ℕ):K) *
      PowerSeries.coeff n (auxK (column P U) t e z)) (E+overhead C H P.R q N) := by
  have x (n : ℕ) := log_nonneg (show (1:ℝ) ≤ n+1 by simp)
  let L := (depth N:ℝ)*C+log (N+1:ℝ)
  have dn := (v N).1.trans (exp_le_exp.mpr (le_add_of_nonneg_right (x N)))
  constructor
  · rw [Nat.cast_pow]
    apply (pow_le_pow_left₀ (Nat.cast_nonneg _) dn q).trans
    rw [← Real.exp_nat_mul]
    exact exp_le_exp.mpr (le_add_of_nonneg_right (add_nonneg (x H) (mul_nonneg (Nat.cast_nonneg _) (x q))))
  intro n hn
  have c := countTerms t e inj bounds
  rw [Fintype.card_fin] at c
  rw [Nat.cast_pow,overhead,← add_assoc]
  apply auxCost _ _ _ _ _ dn (fun j => (bounds j).2) small c n hn
  intro i
  rw [add_sub_cancel_right]
  exact (v N).2 P U i

theorem transfer (P : SectionBasis B m d) (U : ℝ) (τ : K →+* ℂ)
    (t : I → ℕ) (e : I → Fin P.R →₀ ℕ) (z : I → ℤ) (n : ℕ) :
    τ (PowerSeries.coeff n (auxK (column P U) t e z)) =
      PowerSeries.coeff n (auxiliary (genuine (cols P) U τ) t e (fun j => (z j:ℂ))) := by
  rw [← PowerSeries.coeff_map,realize]
  simp_rw [mapColumn]
end I4Base.First
