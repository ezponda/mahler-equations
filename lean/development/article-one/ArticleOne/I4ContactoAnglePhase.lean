import ArticleOne.I4ContactoAngleConstruction
open Real Finset
open scoped Classical
namespace I4Contacto.Angles

def near (θ : ℝ) (n : ℕ) (δ : ℝ) := ∃ k : ℤ, |n*θ-k| ≤ δ

theorem phase {p q i j n : ℕ} (hp : 0 < p) (hq : 0 < q)
    {A B : ℤ} (e : A*(q:ℤ)^j-B*(p:ℤ)^i=1)
    {δ : ℝ} (small : n ≤ δ*((p:ℝ)^i*q^j))
    (dv : p^i ∣ n ∨ q^j ∣ n) : near (A/(p:ℝ)^i) n δ := by
  have pp : 0 < (p:ℝ)^i := by positivity
  have pq : 0 < (q:ℝ)^j := by positivity
  have pd : 0 ≤ δ := nonneg_of_mul_nonneg_left ((Nat.cast_nonneg _).trans small) (mul_pos pp pq)
  have f : (A:ℝ)*(q:ℝ)^j-B*(p:ℝ)^i=1 := by exact_mod_cast e
  rcases dv with ⟨k,rfl⟩|⟨k,rfl⟩
  · refine ⟨k*A,?_⟩
    push_cast
    rw [mul_comm ((p:ℝ)^i),mul_assoc,mul_div_cancel₀ _ pp.ne',sub_self,abs_zero]
    exact pd
  refine ⟨k*B,?_⟩
  have eq : ((↑(q^j*k:ℕ):ℝ)*(A/(p:ℝ)^i)-(↑((k:ℤ)*B):ℝ)) =
      (↑(q^j*k:ℕ):ℝ)/((p:ℝ)^i*q^j) := by
    push_cast
    field_simp
    linear_combination (k:ℝ) * f
  rw [eq,abs_of_nonneg (by positivity)]
  exact (div_le_iff₀ (mul_pos pp pq)).mpr small

theorem exception {p q m : ℕ} {S : Finset ℕ} {t L : ℝ} (hp : 1 < p) (hq : 1 < q)
    (fit : ∀ i ∈ S, i*log p ≤ m*log q)
    (space : ∀ i ∈ S, ∀ j ∈ S, i < j → i*log p+19*t ≤ j*log p)
    (room : L+log q ≤ 19*t)
    {u v s : ℕ} (du : p^u ∣ s) (dv : q^v ∣ s)
    (size : m*log q ≤ u*log p+v*log q+L) :
    ∀ i ∈ S, ∀ j ∈ S, ¬ (p^i ∣ s ∨ q^second p q m i ∣ s) →
      ¬ (p^j ∣ s ∨ q^second p q m j ∣ s) → i=j := by
  have pp : 0 < log p := log_pos (by exact_mod_cast hp)
  have pq : 0 < log q := log_pos (by exact_mod_cast hq)
  have h (i) (hi : i ∈ S) (bad : ¬ (p^i ∣ s ∨ q^second p q m i ∣ s)) :
      u*log p < i*log p ∧ v*log q < second p q m i*log q := by
    have a : u < i := lt_of_not_ge fun z => bad (.inl ((pow_dvd_pow _ z).trans du))
    have b : v < second p q m i := lt_of_not_ge fun z => bad (.inr ((pow_dvd_pow _ z).trans dv))
    exact ⟨mul_lt_mul_of_pos_right (by exact_mod_cast a) pp,mul_lt_mul_of_pos_right (by exact_mod_cast b) pq⟩
  intro i hi j hj bi bj
  obtain ⟨a,b⟩ := h i hi bi
  obtain ⟨c,d⟩ := h j hj bj
  rcases lt_trichotomy i j with l|e|g
  · linarith [space i hi j hj l,(diagonal (p:=p) (i:=j) hq (fit j hj)).2]
  · exact e
  linarith [space j hj i hi g,(diagonal (p:=p) (i:=i) hq (fit i hi)).2]
