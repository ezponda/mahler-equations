import ArticleOne.I4ContactoAngleLevels
open Real Finset
open scoped Classical
namespace I4Contacto.Angles

theorem pairs {p q H : ℕ} {a Y W D ε : ℝ} (hp : 1 < p) (hq : 1 < q)
    (pa : 0 ≤ a) (pw : 0 ≤ W) (px : H < exp a) (py : 2*(H:ℝ)^2 < exp (Y-a-W))
    (fit : a+W ≤ Y) (cost : 1 ≤ exp Y*ε) :
    ∃ T : Finset (ℕ × ℕ),
      (∀ u ∈ T, H < p^u.1 ∧ 2*H^2 < q^u.2 ∧ 1 ≤ (p:ℝ)^u.1*q^u.2*ε) ∧
      ∀ m ∈ levels Y W D a (log q), ∀ i : ℕ, i*log p ∈ Set.Icc a (a+W) →
        (i,second p q m i) ∈ T := by
  let B := (range (⌊(a+W)/log p⌋₊+1)).filter fun i : ℕ => i*log p ∈ Set.Icc a (a+W)
  refine ⟨((levels Y W D a (log q)) ×ˢ B).image (fun z => (z.2,second p q z.1 z.2)),?_,?_⟩
  · intro u hu
    obtain ⟨⟨m,i⟩,hm,rfl⟩ := mem_image.mp hu
    obtain ⟨l,r⟩ := (mem_filter.mp (mem_product.mp hm).2).2
    have low : Y ≤ m*log q := (mem_filter.mp (mem_product.mp hm).1).2
    have d := (diagonal (p:=p) (i:=i) hq (r.trans (fit.trans low))).1
    let j := second p q m i
    have ep : exp (i*log p) = (p:ℝ)^i := by rw [exp_nat_mul,exp_log (by positivity)]
    have eq : exp (j*log q) = (q:ℝ)^j := by rw [exp_nat_mul,exp_log (by positivity)]
    have x := px.trans_le (exp_le_exp.mpr l)
    have y := py.trans_le (exp_le_exp.mpr (show Y-a-W ≤ j*log q by unfold j;dsimp at r;linarith))
    have pe : 0 ≤ ε := nonneg_of_mul_nonneg_right (by linarith : 0 ≤ exp Y*ε) (exp_pos Y)
    have z := cost.trans (mul_le_mul_of_nonneg_right (exp_le_exp.mpr (low.trans d)) pe)
    dsimp only at x ⊢
    rw [ep] at x
    rw [eq] at y
    rw [exp_add,ep,eq] at z
    exact ⟨by exact_mod_cast x,by exact_mod_cast y,z⟩
  intro m hm i hi
  refine mem_image.mpr ⟨(m,i),mem_product.mpr ⟨hm,mem_filter.mpr ⟨mem_range.mpr ?_,hi⟩⟩,rfl⟩
  exact Nat.lt_succ_of_le (Nat.le_floor ((le_div_iff₀ (log_pos (by exact_mod_cast hp : (1:ℝ)<p))).mpr hi.2))
