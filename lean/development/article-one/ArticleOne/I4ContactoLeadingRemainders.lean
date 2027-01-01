import Exact.Elimination

open ArticleI MvPolynomial Finset
open scoped Classical
namespace I4Contacto
noncomputable section

/-- An exponent survives division when none of the selected leading exponents divides it. -/
def avoidsLeading {X I : Type} (m : I → X → ℕ) (v : X → ℕ) :=
  ∀ i, ¬m i ≤ v

set_option maxHeartbeats 1300000 in
/-- A common power of the product of leading coefficients clears the remainders.
The condition on the support retains the actual leading exponents of all the blocks. -/
theorem privateDivisionExactLeading {A Y : Type} [CommRing A] [Algebra K A] [Fintype Y]
    {k r h d : ℕ} (z : A) (y : Y → A) (x : Blocks k r → A)
    (w : Blocks k r → ℕ) (pos : ∀ i, 0 < w i)
    (unique : ∀ u v : Blocks k r → ℕ,
      (∀ i, u i ≤ d) → (∀ i, v i ≤ d) → mass w u = mass w v → u = v)
    (eq : ∀ i : Fin k, Nonempty (PrivateEquation z y x (fun j => j.1 = i) h d)) :
    ∃ (m : Fin k → Blocks k r → ℕ) (F : Fin k → Form Y),
      (∀ i, F i ≠ 0 ∧ Degrees h d (F i)) ∧
      (∀ i j, m i j ≤ d ∧ (j.1 ≠ i → m i j = 0)) ∧
      Pivots z y x (∏ i, aeval (assign z y) (F i)) w (avoidsLeading m) (k*h) (k*d) := by
  choose m F nz deg cap supp positive lower using
    fun i => leadingPrivate (Classical.choice (eq i)) pos unique
  let a (i : Fin k) := aeval (assign z y) (F i)
  have fixed (i : Fin k) : a i ∈ strip z y x h d (· = 0) := fixedOnly z y x (deg i)
  have products (T : Finset (Fin k)) :
      (∏ i ∈ T, a i) ∈ strip z y x (T.card*h) (T.card*d) (· = 0) := by
    induction T using Finset.induction_on with
    | empty => simp only [prod_empty,card_empty,zero_mul]; exact stripOne z y x rfl
    | @insert i T hi ih =>
      rw [prod_insert hi,card_insert_of_notMem hi,Nat.succ_mul,Nat.succ_mul,mul_comm (a i)]
      exact stripMul (p:=fun v => v = 0) (q:=fun v => v = 0) (r:=fun v => v = 0)
        ih (fixed i) (by rintro _ rfl _ rfl; simp)
  refine ⟨m,F,fun i => ⟨nz i,deg i⟩,fun i j => ⟨cap i j,supp i j⟩,?_⟩
  have fixedProd : (∏ i, a i) ∈ strip z y x (k*h) (k*d) (· = 0) := by
    simpa only [card_univ,Fintype.card_fin] using products univ
  refine ⟨fixedProd,fun v notStandard => ?_⟩
  unfold avoidsLeading at notStandard
  push Not at notStandard
  obtain ⟨i,iv⟩ := notStandard
  refine ⟨m i,iv,positive i,?_⟩
  have rest := products (univ.erase i)
  have eqCard : (univ.erase i : Finset (Fin k)).card + 1 = k := by
    rw [card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin]
    have := i.isLt
    omega
  have hh : k*h = (univ.erase i : Finset (Fin k)).card*h+h := by
    simpa only [Nat.add_mul,one_mul] using congrArg (·*h) eqCard.symm
  have dd : k*d = (univ.erase i : Finset (Fin k)).card*d+d := by
    simpa only [Nat.add_mul,one_mul] using congrArg (·*d) eqCard.symm
  rw [← prod_erase_mul _ _ (mem_univ i),mul_assoc,hh,dd]
  exact stripMul (p:=fun v => v = 0) (q:=fun v => mass w v < mass w (m i))
    (r:=fun v => mass w v < mass w (m i)) rest (lower i) (by rintro _ rfl u hu; simpa using hu)

theorem avoidsLeading_reducedBlock {k r d : ℕ} {m : Fin k → Blocks k r → ℕ}
    (cap : ∀ i j, m i j ≤ d ∧ (j.1 ≠ i → m i j = 0))
    {v : Blocks k r → ℕ} (standard : avoidsLeading m v) : reducedBlock d v := by
  intro i
  by_contra no
  push Not at no
  apply standard i
  rintro ⟨j,l⟩
  by_cases e : j = i
  · subst j
    exact (cap i (i,l)).1.trans (no l)
  · rw [(cap i (j,l)).2 e]
    exact Nat.zero_le _

/-- The uniform remainder identity also applies in a polynomial quotient before evaluation. -/
theorem leadingRemainderOfMonomial {A Y X : Type} [CommRing A] [Algebra K A] [Fintype Y] [Fintype X]
    {z : A} {y : Y → A} {x : X → A} {a : A} {w : X → ℕ} {p : (X → ℕ) → Prop}
    {h d B : ℕ} (pivots : Pivots z y x a w p h d) {v : X → ℕ} (small : mass w v ≤ B) :
    a^B*powers x v ∈ strip z y x (B*h) (B*d) (fun u => mass w u ≤ B ∧ p u) := by
  have start : powers x v ∈ strip z y x 0 0 (standard w p B B) := by
    simpa only [pow_zero,one_mul,show powers y 0 = 1 by simp [powers],mul_one] using
      (stripTerm (z:=z) (y:=y) (x:=x) (u:=0) (p:=standard w p B B)
        (le_refl 0) (fun _ => le_refl 0) (show standard w p B B v from ⟨small,Or.inr small⟩))
  simpa only [zero_add] using privateDivision pivots B B start

end
end I4Contacto
