import ArticleOne.I4BaseJetCost
noncomputable section
namespace I4Base.First
open ArticleI I4Dispersa I4Base.Reduction Finset PowerSeries Real
open scoped Classical
variable {K ι I : Type} [Field K] [NumberField K] [Fintype I] {N D u : ℕ} {L : ℝ}

def auxK (A : ι → PowerSeries K) (t : I → ℕ) (e : I → ι →₀ ℕ) (z : I → ℤ) :=
  ∑ j, (z j : K) • ((∏ i ∈ (e j).support, A i ^ e j i)*X^t j)

theorem realize (A : ι → PowerSeries K) (τ : K →+* ℂ) (t : I → ℕ)
    (e : I → ι →₀ ℕ) (z : I → ℤ) :
    PowerSeries.map τ (auxK A t e z) =
      auxiliary (fun i => PowerSeries.map τ (A i)) t e (fun j => (z j:ℂ)) := by
  simp [auxK,auxiliary,smul_eq_C_mul]

theorem intCost (n : ℤ) (h : |(n:ℝ)| ≤ exp L) : IntegralHouse (n:K) L :=
  ⟨n,by simp,fun _ => by simpa using h⟩

theorem auxCost (A : ι → PowerSeries K) (t : I → ℕ) (e : I → ι →₀ ℕ) (z : I → ℤ)
    (a : ∀ i, Budget N D (L-log (N+1:ℝ)) 1 (A i)) (hd : (D:ℝ) ≤ exp L)
    (deg : ∀ j, (e j).degree ≤ u) {E B : ℝ} (small : ∀ j, |(z j:ℝ)| ≤ exp E)
    (count : (Fintype.card I:ℝ) ≤ exp B) (n : ℕ) (hn : n ≤ N) :
    IntegralHouse ((D:K)^u*coeff n (auxK A t e z)) (E+u*L+B) := by
  rw [auxK,map_sum,mul_sum]
  apply IntegralHouse.sum _ _ _ (by simpa using count : ((univ : Finset I).card:ℝ) ≤ exp B)
  intro j _
  rw [map_smul,smul_eq_mul,coeff_mul_X_pow',mul_left_comm]
  apply (intCost _ (small j)).mul
  split
  · exact ((prodCost A (e j) a (e j).support).pad (deg j) hd) _ (by omega)
  · rw [mul_zero]; exact IntegralHouse.zero _

theorem countTerms [Fintype ι] {H : ℕ} (t : I → ℕ) (e : I → ι →₀ ℕ)
    (inj : Function.Injective fun j => (t j,e j)) (bounds : ∀ j, t j ≤ H ∧ (e j).degree ≤ u) :
    (Fintype.card I : ℝ) ≤ exp (log (H+1:ℝ)+Fintype.card ι * log (u+1:ℝ)) := by
  have l (j) (i) : e j i ≤ u := by
    have d := (bounds j).2
    rw [Finsupp.degree_eq_sum] at d
    exact (single_le_sum (f := fun i => e j i) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans d
  let f : I → Fin (H+1) × (ι → Fin (u+1)) :=
    fun j => (⟨t j,Nat.lt_succ_of_le (bounds j).1⟩,fun i => ⟨e j i,Nat.lt_succ_of_le (l j i)⟩)
  have fi : Function.Injective f := by
    intro i j h
    apply inj
    apply Prod.ext
    · exact congrArg (fun z => z.1.val) h
    · apply Finsupp.ext
      intro k
      exact congrArg (fun z => (z.2 k).val) h
  have c := Fintype.card_le_of_injective f fi
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fun,Fintype.card_fin] at c
  rw [exp_add,exp_nat_mul,exp_log (by positivity),exp_log (by positivity)]
  exact_mod_cast c
end I4Base.First
