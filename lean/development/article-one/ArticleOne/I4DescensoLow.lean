import ArticleOne.I4DescensoGrouped
namespace I4Descenso
open Finset PowerSeries Layout
noncomputable section

def Low (w : ℕ) (f g : PS) := ∀ n ≤ w, coeff n f = coeff n g

theorem Low.mul {w : ℕ} {f g a b : PS} (h : Low w f g) (k : Low w a b) :
    Low w (f*a) (g*b) := by
  intro n hn
  rw [coeff_mul,coeff_mul]
  refine sum_congr rfl fun ⟨i,j⟩ hij => ?_
  have e : i+j=n := mem_antidiagonal.mp hij
  rw [h i (by omega),k j (by omega)]

theorem Low.prod {N w : ℕ} (s : Slots N) (f g : Fin N → PS)
    (h : ∀ k ∈ s, Low w (f k) (g k)) : Low w (∏ k ∈ s, f k) (∏ k ∈ s, g k) := by
  induction s using Finset.induction_on with
  | empty => intro n _; simp
  | @insert k s hk ih =>
    rw [prod_insert hk,prod_insert hk]
    exact (h k (mem_insert_self _ _)).mul (ih fun l hl => h l (mem_insert_of_mem hl))

theorem Low.addHigh {w : ℕ} (f g : PS)
    (h : ∀ n, coeff n g ≠ 0 → w < n) : Low w f (f+g) := by
  intro n hn
  have z : coeff n g = 0 := by_contra fun ne => (h n ne).not_ge hn
  rw [map_add,z,add_zero]

theorem Low.constant {w : ℕ} (f : PS)
    (h : ∀ n, coeff n f ≠ 0 → n ≠ 0 → w < n) : Low w f (C (coeff 0 f)) := by
  intro n hn
  by_cases z : n = 0
  · simp [z]
  · have eq : coeff n f = 0 := by_contra fun ne => (h n ne z).not_ge hn
    simp [coeff_C,z,eq]

theorem Low.replace {N B D w x : ℕ} {J : Type} [Fintype J] (L : J → Layout N B D)
    (F : J → Factors N) (c : J → ℚ) (full : J → Fin N → PS)
    (low : ∀ j k, k ∈ (L j).M → Low w ((F j).f k) (full j k))
    {Z : ℕ → ℚ} (win : Window x w Z
      (fun h => coeff h (∑ j, (c j * coeff x (side (F j) (L j).P)) • side (F j) (L j).M))) :
    Window x w Z (fun h => coeff h (∑ j, (c j * coeff x (side (F j) (L j).P)) •
      (∏ k ∈ (L j).M, full j k))) := by
  refine ⟨win.gap,?_⟩
  intro h hh
  rw [win.copy h hh,map_sum,map_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [map_smul,map_smul,side,side,Low.prod _ _ _ (low j) h hh]
end
end I4Descenso
