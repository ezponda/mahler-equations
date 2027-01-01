import ArticleOne.I4ContactoTwoPrimeLocal

open ArticleI ArticleI.Manuscript Real Finset NumberField
open scoped Classical
namespace I4Contacto.Angles
noncomputable section

/-- At the start of §6.5 the discarded rays can be absorbed in (i) or (ii). -/
theorem FaceSupport.absorbTwoPrimeRays {S : Alphabet} {ι : Type} [Fintype ι]
    (base : ι → Expn S) {p q U : ℕ} (hp : p.Prime) (hq : q.Prime)
    {c loss : ℝ} (pc : 0 < c) (pos : ∀ i, 1 < index S (base i))
    {allow : ℕ → Prop} (cover : FaceSupport base p q c loss U allow)
    (absorbed : ∀ i, p ∣ index S (base i) ∨ ∃ j : ℕ, index S (base i) = q^j) :
    ∃ c' loss', 0 < c' ∧ TwoPrimeSupport p q c' loss' allow := by
  let W : ℝ := 1+∑ i, log (index S (base i))
  have pW : 0 < W := by
    have nonneg : 0 ≤ ∑ i, log (index S (base i)) :=
      sum_nonneg fun i _ => log_natCast_nonneg _
    unfold W
    linarith
  have upper (i : ι) : log (index S (base i)) ≤ W := by
    have le : log (index S (base i)) ≤ ∑ j, log (index S (base j)) :=
      single_le_sum (fun j _ => log_natCast_nonneg (index S (base j))) (mem_univ i)
    unfold W
    linarith
  have logP : 0 < log (p:ℝ) := log_pos (by exact_mod_cast hp.one_lt)
  let c' := min c (log (p:ℝ)/W)
  have pc' : 0 < c' := lt_min pc (div_pos logP pW)
  let loss' := max loss (max (c'*log U) (log U))
  have oldLoss : loss ≤ loss' := le_max_left _ _
  have smallLoss : c'*log U ≤ loss' := (le_max_left _ _).trans (le_max_right _ _)
  have qLoss : log U ≤ loss' := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨c',loss',pc',?_⟩
  intro t ht
  rcases cover t ht with cofactor|dominant|ray
  · exact Or.inl (cofactor.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr oldLoss) (by positivity)))
  · refine Or.inr (le_trans ?_ dominant)
    have ca := mul_le_mul_of_nonneg_right (min_le_left c (log (p:ℝ)/W)) (log_natCast_nonneg t)
    linarith
  · obtain ⟨i,u,k,pu,leU,eq⟩ := ray
    let b := index S (base i)
    have posB : 0 < b := Nat.zero_lt_one.trans (pos i)
    have pt : 0 < t := by rw [eq]; exact Nat.mul_pos pu (Nat.pow_pos posB)
    have lu : log (u:ℝ) ≤ log U := log_le_log (Nat.cast_pos.mpr pu) (Nat.cast_le.mpr leU)
    rcases absorbed i with hd|⟨j,hb⟩
    · have vd : p^k ∣ t := by
        rw [eq]
        exact (pow_dvd_pow_of_dvd hd k).trans (dvd_mul_left _ _)
      have kval : (k:ℝ) ≤ (t.factorization p:ℝ) := by
        exact_mod_cast (hp.pow_dvd_iff_le_factorization pt.ne').mp vd
      have cB : c'*log (b:ℝ) ≤ log p :=
        (mul_le_mul_of_nonneg_left (upper i) pc'.le).trans
          ((le_div_iff₀ pW).mp (min_le_right c (log (p:ℝ)/W)))
      have logT : log (t:ℝ) = log u+(k:ℝ)*log b := by
        rw [eq,Nat.cast_mul,Nat.cast_pow,log_mul (by positivity) (by positivity),log_pow]
      refine Or.inr ?_
      rw [logT]
      calc
        c'*(log u+(k:ℝ)*log b)-loss' ≤ (k:ℝ)*(c'*log b) := by
          nlinarith only [(mul_le_mul_of_nonneg_left lu pc'.le).trans smallLoss]
        _ ≤ (k:ℝ)*log p := mul_le_mul_of_nonneg_left cB (Nat.cast_nonneg k)
        _ ≤ (t.factorization p:ℝ)*log p := mul_le_mul_of_nonneg_right kval logP.le
    · have eq' : t = u*q^(j*k) := by rw [eq,hb,pow_mul]
      have vd : q^(j*k) ∣ t := by rw [eq']; exact dvd_mul_left _ _
      have kval := (hq.pow_dvd_iff_le_factorization pt.ne').mp vd
      have hq1 : (1:ℝ) ≤ q := by exact_mod_cast hq.one_lt.le
      have hp1 : (1:ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
      have uE : (u:ℝ) ≤ exp loss' := (log_le_log_iff (Nat.cast_pos.mpr pu) (exp_pos _)).mp
        (by rw [log_exp]; exact lu.trans qLoss)
      refine Or.inl ?_
      calc
        (t:ℝ) = (u:ℝ)*(q:ℝ)^(j*k) := by rw [eq',Nat.cast_mul,Nat.cast_pow]
        _ ≤ exp loss'*(q:ℝ)^t.factorization q :=
          mul_le_mul uE (pow_le_pow_right₀ hq1 kval) (by positivity) (exp_pos _).le
        _ ≤ (p:ℝ)^t.factorization p*(q:ℝ)^t.factorization q*exp loss' := by
          rw [mul_comm (exp loss'),mul_assoc]
          exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ hp1)

theorem twoPrimeSupport_iff_emptyRays {S : Alphabet} {ι : Type} [IsEmpty ι]
    (base : ι → Expn S) {p q U : ℕ} {c loss : ℝ} {allow : ℕ → Prop} :
    TwoPrimeSupport p q c loss allow ↔ FaceSupport base p q c loss U allow := by
  constructor
  · intro h t ht
    rcases h t ht with left|right
    · exact Or.inl left
    · exact Or.inr (Or.inl right)
  · intro h t ht
    rcases h t ht with left|right|⟨i,_⟩
    · exact Or.inl left
    · exact Or.inr right
    · exact isEmptyElim i

/-- The prescribed-place result when every originally listed ray is discarded by §6.5. -/
theorem twoPrimeFamilyOfAbsorbableRaysAtPlace {E I ι : Type} [Field E] [NumberField E]
    [Fintype I] [Fintype ι] {S : Alphabet} {α : K} (a : Family S I)
    (v : I4Descenso.Place E) (φ : K →+* I4Descenso.evaluationField v)
    (nz : α ≠ 0) (lt : ‖φ α‖ < 1)
    (base : ι → Expn S) (pos : ∀ i, 1 < index S (base i))
    {p q U : ℕ} (hp : p.Prime) (hq : q.Prime) (ne : p ≠ q)
    {c loss : ℝ} (pc : 0 < c) (cover : FaceSupport base p q c loss U (operatorSupport a))
    (absorbed : ∀ i, p ∣ index S (base i) ∨ ∃ j : ℕ, index S (base i) = q^j) :
    FaceLocalBound φ a.series α := by
  obtain ⟨c',loss',pc',pure⟩ := cover.absorbTwoPrimeRays base hp hq pc pos absorbed
  exact twoPrimeFamilyAtPlace a v φ nz lt hp hq ne pc' pure

end
end I4Contacto.Angles
