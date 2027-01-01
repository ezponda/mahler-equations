import ArticleOne.I4ContactoAngleScales
open Real Finset Matrix
open scoped Classical
namespace I4Contacto.Angles
noncomputable section

def rayPower (b : ℕ) (X : ℝ) := b^⌊log X/log b⌋₊

lemma rayDivides {b u k : ℕ} (p : 1 < b) (hu : 0 < u) {X M : ℝ}
    (m : (u:ℝ) ≤ M) (l : 1 ≤ X) (h : X*M ≤ u*(b:ℝ)^k) :
    rayPower b X ∣ u*b^k := by
  have pm : 0 < M := lt_of_lt_of_le (by exact_mod_cast hu) m
  have low : X ≤ (b:ℝ)^k := by
    apply le_of_mul_le_mul_right _ pm
    exact h.trans (by rw [mul_comm];exact mul_le_mul_of_nonneg_left m (by positivity))
  apply dvd_mul_of_dvd_right
  apply pow_dvd_pow
  apply Nat.floor_le_of_le
  rw [div_le_iff₀ (log_pos (by exact_mod_cast p : (1:ℝ)<b)),← log_pow]
  exact log_le_log (by linarith) low

lemma rayNested {b : ℕ} (_p : 1 < b) {X Y : ℝ} (px : 0 < X) (le : X ≤ Y) :
    rayPower b X ∣ rayPower b Y :=
  pow_dvd_pow _ (Nat.floor_mono (div_le_div_of_nonneg_right (log_le_log px le) (log_natCast_nonneg b)))

variable {σ ι : Type}

def rayRow (I : Finset ι) (D : σ → ι → ℕ) (C : ℕ) (j : σ) (a : Option ↥I → ℤ) :=
  ∃ c : Option ↥I → ℤ, (∀ i, c i ≠ 0 ∧ (c i).natAbs ≤ C) ∧
    a none = c none ∧ ∀ i, a (some i) = c (some i)*D j i

def rayVector (θ : ℝ) (R : ι → ℕ) (I : Finset ι) : Option ↥I → ℝ
  | none => θ
  | some i => θ*R i

theorem rayTest {I : Finset ι} {J : Finset σ} {C : ℕ} {D : σ → ι → ℕ}
    {R : ι → ℕ} {θ δ : ℝ} {j : σ} (hj : j ∈ J)
    (ok : j ∉ failures J I (rayRow I D C) (rayVector θ R I) δ)
    (V : ι → ℕ) (eq : ∀ i ∈ I, V i = D j i * R i)
    (c : Option ↥I → ℤ) (hc : ∀ i, c i ≠ 0 ∧ (c i).natAbs ≤ C) (k : ℤ) :
    δ < |θ*((c none:ℝ)+∑ i : ↥I, (c (some i):ℝ)*V i)-k| := by
  let a : Option ↥I → ℤ := fun i => Option.elim i (c none) (fun u => c (some u)*D j u)
  by_contra! h
  apply ok
  refine mem_filter.mpr ⟨hj,a,⟨c,hc,rfl,fun _ => rfl⟩,k,?_⟩
  have e : ∑ i, (a i:ℝ)*rayVector θ R I i = θ*((c none:ℝ)+∑ i : ↥I, (c (some i):ℝ)*V i) := by
    rw [Fintype.sum_option,mul_add,mul_sum]
    congr 1
    · exact mul_comm _ _
    apply sum_congr rfl
    intro i _
    rw [eq _ i.property]
    simp only [a,Option.elim,rayVector,Int.cast_mul,Int.cast_natCast,Nat.cast_mul]
    ring
  rwa [e]
