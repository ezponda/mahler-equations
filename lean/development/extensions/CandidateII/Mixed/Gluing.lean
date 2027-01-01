import Core.Skeleton150

/-!
# The exclusion used in the gluing step (Lemma `mixed:gluing`)

In the gluing of the variable Witt tuple with the constant one, a scalar
dependence between the two families leads to `σ f / f = γ a^e` with `a` the
reduced weight `Ā_c` at a variable site `m`, `γ ∈ C^×` and `e > 0`: the constant
weights contribute only constants. Condition (K1) with exponents `(e, 0)`
excludes it (`gluing_exclusion`, and `gluing_exclusion'` for `(0, e)`).
This is the formal content of the sentence "(K1) with exponents `(e,0)` is the
nonvanishing" in the dependency table of `mixed:gluing`; the reduction of a
joint dependence to this equation is in the modules `Joint*` (`joint_actual_generic`).
-/

set_option autoImplicit false

noncomputable section
namespace CandidateII.Mixed

open II106 II150

variable {l q : ℕ} {C : Type} [Field C]
  {I : Type} {G : I → Type} {Ω E : Type} [Field Ω] [Field E]

theorem gluing_exclusion (t : Data l q I G) (w : World C Ω E) (h : Local21 t w)
    {i : I} {m : ℕ} (hm : valid l q m) {f : Ω} (hf : f ≠ 0) {γ : C} (hγ : γ ≠ 0)
    {e : ℕ} (he : 0 < e) :
    w.σ f / f ≠ w.c γ * weightAt w m (t.A i) ^ e := by
  intro heq
  have h1 := (h.2.2.1 i m i m hm hm f hf γ hγ e 0 (by rw [pow_zero, div_one]; exact heq)).1
  omega

theorem gluing_exclusion' (t : Data l q I G) (w : World C Ω E) (h : Local21 t w)
    {i : I} {m : ℕ} (hm : valid l q m) {f : Ω} (hf : f ≠ 0) {γ : C} (hγ : γ ≠ 0)
    {e : ℕ} (he : 0 < e) :
    w.σ f / f ≠ w.c γ / weightAt w m (t.A i) ^ e := by
  intro heq
  have h1 := (h.2.2.1 i m i m hm hm f hf γ hγ 0 e
    (by rw [pow_zero, ← div_eq_mul_one_div]; exact heq)).1
  omega

end CandidateII.Mixed
