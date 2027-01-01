import Mathlib

/-!
# Counting jet positions after Smith reduction (Article II, profiles:smith)

Length n means reduction modulo u^n, so order J corresponds to length J + 1.
The index set lists nonzero diagonal factors, with a separate index for
each occurrence of an exponent. We count surviving monomials only.
Smith reduction, the identification with the transport matrix and the
passage to transcendence degree are outside this module.
-/

set_option autoImplicit false

namespace BetaII.JetRank

/-- Input degrees whose image under multiplication by u^e survives modulo u^n. -/
def surviving (e n : ℕ) : Finset ℕ :=
  (Finset.range n).filter (fun k => e + k < n)

theorem surviving_eq_range (e n : ℕ) :
    surviving e n = Finset.range (n - e) := by
  ext k
  simp only [surviving, Finset.mem_filter, Finset.mem_range]
  omega

theorem surviving_card (e n : ℕ) : (surviving e n).card = n - e := by
  rw [surviving_eq_range, Finset.card_range]

variable {ι : Type*} (s : Finset ι) (e : ι → ℕ)

/-- Tag each surviving degree by its diagonal index. -/
def positions (n : ℕ) : Finset (Σ _ : ι, ℕ) :=
  s.sigma (fun i => surviving (e i) n)

/-- Distinct surviving inputs have distinct output positions. -/
theorem shift_injective :
    Function.Injective (fun p : (Σ _ : ι, ℕ) => Sigma.mk (β := fun _ : ι => ℕ)
      p.1 (e p.1 + p.2)) := by
  rintro ⟨i, k⟩ ⟨j, l⟩ h
  have hij : i = j := congrArg Sigma.fst h
  subst j
  have hkl : e i + k = e i + l :=
    congrArg (fun p : (Σ _ : ι, ℕ) => p.2) h
  have : k = l := Nat.add_left_cancel hkl
  subst l
  rfl

/-- Combinatorial rank of the truncated diagonal, indexed by length. -/
def jetRank (n : ℕ) : ℕ := (positions s e n).card

theorem rank_formula (n : ℕ) :
    jetRank s e n = ∑ i ∈ s, (n - e i) := by
  simp only [jetRank, positions, Finset.card_sigma, surviving_card]

theorem rank_zero : jetRank s e 0 = 0 := by
  simp [rank_formula]

theorem rank_succ (J : ℕ) :
    jetRank s e (J + 1) = jetRank s e J + (s.filter (fun i => e i ≤ J)).card := by
  have step (i : ι) :
      J + 1 - e i = (J - e i) + (if e i ≤ J then 1 else 0) := by
    split <;> omega
  rw [rank_formula, rank_formula]
  simp only [step, Finset.sum_add_distrib]
  rw [← Finset.sum_filter]
  simp

/-- Includes the jump from the empty jet to order zero. -/
theorem rank_jump (J : ℕ) :
    jetRank s e (J + 1) - jetRank s e J = (s.filter (fun i => e i ≤ J)).card := by
  rw [rank_succ, Nat.add_sub_cancel_left]

theorem rank_monotone : Monotone (jetRank s e) := by
  intro m n h
  rw [rank_formula, rank_formula]
  exact Finset.sum_le_sum (fun i _ => Nat.sub_le_sub_right h (e i))

theorem jump_monotone :
    Monotone (fun J : ℕ => jetRank s e (J + 1) - jetRank s e J) := by
  intro m n h
  simp only [rank_jump]
  apply Finset.card_le_card
  intro i hi
  obtain ⟨his, him⟩ := Finset.mem_filter.mp hi
  exact Finset.mem_filter.mpr ⟨his, le_trans him h⟩

end BetaII.JetRank
