import ArticleOne.I4ContactoAngleRayApprox
open ArticleI ArticleI.Manuscript Real Finset Matrix
open scoped Classical
namespace I4Contacto.Angles
noncomputable section

def rayProfile {S : Alphabet} {ι : Type} (base : ι → Expn S) : Option ι → S → ℝ
  | none => 0
  | some i => Effective.direction (base i)

def rayQuotient {S : Alphabet} {ι : Type} (base : ι → Expn S) (X M : ℝ) (E : ℕ → ℕ) (j : ℕ) (i : ι) :=
  index S (powerQuotient (base i) X M (E j))

theorem raySeparatedOfSchedule {S : Alphabet} {ι : Type} (hs : PrimeSet S) (I : Finset ι)
    (base : ↥I → Expn S) (basePos : ∀ i, 1 < index S (base i))
    {B A ν Δ : ℝ} (pB : 0 ≤ B) (pA : 0 ≤ A) (pν : 0 < ν)
    (bB : ∀ i, log (index S (base i)) ≤ B)
    (distinct : ∀ i j : Option ↥I, i ≠ j →
      ∃ p, Δ ≤ |rayProfile base i p-rayProfile base j p|)
    (E : ℕ → ℕ)
    (schedule : ∀ j > 0, 2*(∑ k ∈ range j, (E k:ℝ))+
       (2*Fintype.card (Option ↥I)*B+Fintype.card (Option ↥I)*A+ν+1) < (E j:ℝ)*Δ) :
  ∀ {X M : ℝ} {C : ℕ} (pX : 1 ≤ X) (Mpos : 0 < M) (pM : 1 ≤ log M) (small : 0 < C) (cap : (C:ℝ) ≤ M^A)
  (level : Option ↥I ↪ ℕ) (T : Matrix (Option ↥I) (Option ↥I) ℤ),
  (∀ j, ∃ c : Option ↥I → ℤ, (∀ i, c i ≠ 0 ∧ (c i).natAbs ≤ C) ∧
    T j none = c none ∧
    ∀ i : ↥I, T j (some i) = c (some i)*rayQuotient base X M E (level j) i) →
  ∀ u v, u ≠ v → M^(ν+1) < (bandRatioHeight (signedTerm T u) (signedTerm T v):ℝ) := by
  let n := Fintype.card (Option ↥I)
  intro X M C pX Mpos pM small cap level T rows
  choose c hc h0 h1 using rows
  let w := rayProfile base
  let D (j : Option ↥I) : Option ↥I → Expn S :=
    fun i => Option.elim i 0 (fun i => powerQuotient (base i) X M (E (level j)))
  have fact (i j) : (T i j).natAbs = (c i j).natAbs*index S (D i j) := by
    cases j with
    | none => simp [h0,D,index]
    | some j => rw [h1,Int.natAbs_mul,Int.natAbs_natCast];rfl
  have pm : 1 < M := by
    by_contra! h
    linarith [log_nonpos Mpos.le h]
  have logC : log C ≤ A*log M := by
    have z := log_le_log (show 0 < (C:ℝ) by exact_mod_cast small) cap
    simpa only [log_rpow Mpos,mul_comm (log M) A] using z
  have pE (i : ℕ) : (0:ℝ) ≤ (E i:ℝ) := Nat.cast_nonneg _
  have gr : ∀ j > 0, (∑ k ∈ range j, (E k:ℝ))*log M + 2*n*B+n*log C+(ν+1)*log M <
      (E j:ℝ)*log M*Δ := by
    intro j pj
    have r := schedule j pj
    have z := mul_lt_mul_of_pos_right r (show 0 < log M by linarith)
    have b : 0 ≤ 2*(n:ℝ)*B := by positivity
    have u := mul_le_mul_of_nonneg_left pM b
    have v := mul_le_mul_of_nonneg_left logC (Nat.cast_nonneg n)
    have w : 0 ≤ (∑ k ∈ range j, (E k:ℝ))*log M :=
      mul_nonneg (sum_nonneg fun _ _ => pE _) (by linarith)
    nlinarith only [z,u,v,w]
  refine separatedTerms hs T level D (fun i j => (c i j).natAbs) fact
    (fun i j => Int.natAbs_pos.mpr (hc i j).1) (fun i j => (hc i j).2) w (fun j => E j)
    pm.le pE pB ?_ distinct (fun j _ hj => gr j hj) ?_
  · intro j p
    cases j with
    | none => exact ⟨le_rfl,zero_le_one⟩
    | some i =>
      exact ⟨(Effective.bounded hs (base i)).1 p,(Effective.bounded hs (base i)).2 p⟩
  intro i j p
  cases j with
  | none => simpa [D,w,rayProfile] using pB
  | some j => exact (quotientApprox hs _ (basePos j) pX pm.le _ p).trans (bB j)

theorem raySeparated {S : Alphabet} {ι : Type} (hs : PrimeSet S) (I : Finset ι)
    (base : ↥I → Expn S) (basePos : ∀ i, 1 < index S (base i))
    {B A ν Δ : ℝ} (pB : 0 ≤ B) (pA : 0 ≤ A) (pν : 0 < ν)
    (bB : ∀ i, log (index S (base i)) ≤ B)
    (pΔ : 0 < Δ) (distinct : ∀ i j : Option ↥I, i ≠ j →
      ∃ p, Δ ≤ |rayProfile base i p-rayProfile base j p|) :
    ∃ E : ℕ → ℕ, E 0 = 0 ∧
      ∀ {X M : ℝ} {C : ℕ} (pX : 1 ≤ X) (Mpos : 0 < M) (pM : 1 ≤ log M) (small : 0 < C) (cap : (C:ℝ) ≤ M^A)
      (level : Option ↥I ↪ ℕ) (T : Matrix (Option ↥I) (Option ↥I) ℤ),
      (∀ j, ∃ c : Option ↥I → ℤ, (∀ i, c i ≠ 0 ∧ (c i).natAbs ≤ C) ∧
        T j none = c none ∧
        ∀ i : ↥I, T j (some i) = c (some i)*rayQuotient base X M E (level j) i) →
      ∀ u v, u ≠ v → M^(ν+1) < (bandRatioHeight (signedTerm T u) (signedTerm T v):ℝ) := by
  let c₀ := 2*Fintype.card (Option ↥I)*B+Fintype.card (Option ↥I)*A+ν+1
  let E := exponents Δ c₀
  refine ⟨E,by rw [show E 0=exponents Δ c₀ 0 from rfl,exponents],?_⟩
  apply raySeparatedOfSchedule hs I base basePos pB pA pν bB distinct E
  intro j hj
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  have r := exponentGap (Δ:=Δ) (C:=c₀) pΔ k
  change 2*(∑ j : Fin (k+1), (E j:ℝ))+c₀ < (E (k+1):ℝ)*Δ at r
  simpa only [Fin.sum_univ_eq_sum_range (fun j => (E j:ℝ)) (k+1)] using r
