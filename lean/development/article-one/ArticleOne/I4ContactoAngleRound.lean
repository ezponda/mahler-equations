import ArticleOne.I4ContactoAngleSegment
open Real
namespace I4Contacto.Angles

lemma inward {l r x a : ℝ} (pa : 0 < a) (pl : 0 ≤ l) (wide : l+a ≤ r)
    (hx : x ∈ Set.Icc l r) :
    ∃ i : ℕ, (i:ℝ)*a ∈ Set.Icc l r ∧ |x-i*a| ≤ a := by
  have p := pl.trans hx.1
  have fl := (le_div_iff₀ pa).mp (Nat.floor_le (div_nonneg p pa.le))
  have fr := (div_lt_iff₀ pa).mp (Nat.lt_floor_add_one (x/a))
  rw [add_mul,one_mul] at fr
  by_cases b : l ≤ (⌊x/a⌋₊:ℝ)*a
  · exact ⟨_,⟨b,fl.trans hx.2⟩,abs_le.mpr ⟨by linarith,by linarith⟩⟩
  refine ⟨⌊x/a⌋₊+1,?_⟩
  push_cast
  rw [Set.mem_Icc,abs_le]
  exact ⟨⟨by linarith [hx.1],by linarith⟩,by linarith,by linarith⟩

noncomputable def second (p q m i : ℕ) := m-⌊i*log p/log q⌋₊

lemma diagonal {p q m i : ℕ} (hq : 1 < q) (fit : i*log p ≤ m*log q) :
    m*log q ≤ i*log p+second p q m i*log q ∧
    i*log p+second p q m i*log q < m*log q+log q := by
  have pq : 0 < log q := log_pos (by exact_mod_cast hq)
  have f := (le_div_iff₀ pq).mp (Nat.floor_le
    (div_nonneg (mul_nonneg (Nat.cast_nonneg i) (log_natCast_nonneg p)) pq.le))
  have u := (div_lt_iff₀ pq).mp (Nat.lt_floor_add_one (i*log p/log q))
  have le : ⌊i*log p/log q⌋₊ ≤ m :=
    Nat.floor_le_of_le ((div_le_iff₀ pq).mpr fit)
  rw [second,Nat.cast_sub le]
  constructor <;> linarith

theorem rounded {p q m : ℕ} (hp : 1 < p) (hq : 1 < q) {l r z P : ℝ}
    (pl : 0 ≤ l) (wide : l+log p ≤ r) (fit : r ≤ m*log q)
    (near : |z-m*log q| ≤ log q) (margin : log p+2*log q ≤ P)
    (x : ℝ) (hx : x ∈ Set.Icc l r) :
    ∃ i : ℕ, i*log p ∈ Set.Icc l r ∧ |x-i*log p| ≤ P ∧
      |z-x-second p q m i*log q| ≤ P := by
  have pp : 0 < log p := log_pos (by exact_mod_cast hp)
  obtain ⟨i,hi,e⟩ := inward pp pl wide hx
  obtain ⟨a,b⟩ := diagonal (p:=p) (i:=i) hq (hi.2.trans fit)
  rw [abs_le] at near e
  refine ⟨i,hi,abs_le.mpr ⟨by linarith,by linarith⟩,abs_le.mpr ⟨by linarith,by linarith⟩⟩
