import ArticleOne.I4ContactoAnglePhase
open Real Finset
open scoped Classical
namespace I4Contacto.Angles

theorem tests {p q m H : ℕ} {S : Finset ℕ} {t L ε : ℝ} (hp : 1 < p) (hq : 1 < q)
    (fit : ∀ i ∈ S, i*log p ≤ m*log q)
    (space : ∀ i ∈ S, ∀ j ∈ S, i < j → i*log p+19*t ≤ j*log p)
    (room : L+log q ≤ 19*t)
    (g : ∀ i ∈ S, good p q H ε i (second p q m i)) :
    ∃ θ : ↥S → ℝ, (∀ i, admissible H ε (θ i)) ∧
      ∀ s : ℕ, ((∃ u v : ℕ, p^u ∣ s ∧ q^v ∣ s ∧ m*log q ≤ u*log p+v*log q+L) ∨
        (∀ i ∈ S, p^i ∣ s)) →
      ∃ E : Finset ↥S, E.card ≤ 1 ∧ ∀ n : ℕ, s ∣ n → ∀ δ : ℝ, 0 ≤ δ → n ≤ δ*(q:ℝ)^m →
        ∀ i ∉ E, near (θ i) n δ := by
  choose A B bez adm using fun i : ↥S => g i i.property
  refine ⟨fun i => (A i:ℝ)/(p:ℝ)^i.val,adm,?_⟩
  intro s hs
  let E := univ.filter fun i : ↥S => ¬ (p^i.val ∣ s ∨ q^second p q m i.val ∣ s)
  refine ⟨E,card_le_one.mpr ?_,?_⟩
  · intro i hi j hj
    rcases hs with ⟨u,v,du,dv,b⟩|all
    · exact Subtype.ext (exception hp hq fit space room du dv b i i.property j j.property
        (mem_filter.mp hi).2 (mem_filter.mp hj).2)
    exact ((mem_filter.mp hi).2 (.inl (all _ i.property))).elim
  intro n dv δ pd small i hi
  have a := exp_le_exp.mpr (diagonal (p:=p) (i:=i.val) hq (fit i i.property)).1
  rw [exp_add,exp_nat_mul,exp_nat_mul,exp_nat_mul,exp_log (by positivity),exp_log (by positivity)] at a
  apply phase (by omega : 0 < p) (by omega : 0 < q) (bez i)
    (small.trans (mul_le_mul_of_nonneg_left a pd))
  have ok : p^i.val ∣ s ∨ q^second p q m i.val ∣ s :=
    Classical.byContradiction fun h => hi (mem_filter.mpr ⟨mem_univ _,h⟩)
  exact ok.imp (fun h => h.trans dv) (fun h => h.trans dv)
