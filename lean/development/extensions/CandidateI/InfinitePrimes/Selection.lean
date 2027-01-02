import Mathlib

/-! Countably many open tests on finite tuples of sets of primes.
The members of a tuple share a cut. No enumeration of infinite subsets is used. -/
set_option autoImplicit false
noncomputable section
namespace CandidateI.InfinitePrimes
open Filter Finset
open scoped Classical Topology

/-- The elements of `S` up to `x`. -/
def cut (x : ℕ) (S : Set ℕ) : Finset ℕ := (Iic x).filter (· ∈ S)

@[simp] theorem mem_cut {x p : ℕ} {S : Set ℕ} : p ∈ cut x S ↔ p ≤ x ∧ p ∈ S := by
  simp [cut]

/-- `S` is a nonempty set of primes. -/
def PrimeIndex (S : Set ℕ) : Prop := S.Nonempty ∧ ∀ p ∈ S, Nat.Prime p

/-- The index set of Corollary 1.3: the nonempty sets `S` of primes, finite or infinite, with `S \ P` finite. -/
abbrev Index (P : Set ℕ) := {S : Set ℕ // PrimeIndex S ∧ (S \ P).Finite}

/-- The sets of a finite tuple are nonempty sets of primes, and those with the same colour (`G` or `T`) are distinct. -/
def Valid {n : ℕ} (b : Fin n → Bool) (S : Fin n → Set ℕ) : Prop :=
  (∀ i, PrimeIndex (S i)) ∧ Function.Injective fun i => (b i, S i)

theorem eventually_valid {n : ℕ} {b : Fin n → Bool} {S : Fin n → Set ℕ}
    (h : Valid b S) :
    ∀ᶠ x in atTop, Valid b (fun i => (cut x (S i) : Set ℕ)) := by
  have ne : ∀ᶠ x in atTop, ∀ i, PrimeIndex (cut x (S i) : Set ℕ) := by
    refine eventually_all.mpr fun i => ?_
    obtain ⟨p,hp⟩ := (h.1 i).1
    filter_upwards [eventually_ge_atTop p] with x hx
    exact ⟨⟨p, mem_cut.mpr ⟨hx,hp⟩⟩, fun q hq => (h.1 i).2 q (mem_cut.mp hq).2⟩
  have inj : ∀ᶠ x in atTop, ∀ i j, (b i, (cut x (S i) : Set ℕ)) =
      (b j, (cut x (S j) : Set ℕ)) → i = j := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases eq : S i = S j
    · exact Eventually.of_forall fun _ e => h.2 (Prod.ext (Prod.mk.inj e).1 eq)
    obtain ⟨p,hp⟩ := not_forall.mp (mt Set.ext eq)
    filter_upwards [eventually_ge_atTop p] with x hx e
    have := Set.ext_iff.mp (Prod.mk.inj e).2 p
    exact (hp (by simpa [hx] using this)).elim
  filter_upwards [ne,inj] with _ a d
  exact ⟨a, fun {i j} => d i j⟩

/-- All the sets avoid the same interval. -/
def Gap {n : ℕ} (S : Fin n → Set ℕ) (x y : ℕ) : Prop :=
  ∀ i p, p ∈ S i → x < p → y < p

/-- The diagonal bound is uniform over the finitely many traces of each tuple. -/
theorem select {ι : Type} [Countable ι] (arity : ι → ℕ)
    (test : ∀ t, (Fin (arity t) → Set ℕ) → Prop)
    (stable : ∀ t (A : Fin (arity t) → Finset ℕ),
      ∃ y : ℕ, ∀ S : Fin (arity t) → Set ℕ,
        (∀ i p, p ≤ y → (p ∈ S i ↔ p ∈ A i)) →
        test t (fun i => (A i : Set ℕ)) → test t S) :
    ∃ H : ℕ → ℕ, (∀ x, x ^ 2 < H x ∧ x < H x) ∧
      ∀ t (S : Fin (arity t) → Set ℕ),
        (∀ᶠ x in atTop, test t (fun i => (cut x (S i) : Set ℕ))) →
        (∃ᶠ x in atTop, Gap S x (H x)) → test t S := by
  classical
  choose y hy using stable
  obtain ⟨e, he⟩ := Countable.exists_injective_nat ι
  let T (x : ℕ) := {t : ι // e t ≤ x}
  have ft (x : ℕ) : Finite (T x) :=
    Finite.of_injective (fun t : T x => (⟨e t.val,mem_Iic.mpr t.property⟩ : ↥(Iic x : Finset ℕ)))
      (fun _ _ h => Subtype.ext (he (congrArg Subtype.val h)))
  let bound (x : ℕ) (t : ι) := (Finset.univ :
    Finset (Fin (arity t) → ↥(Iic x : Finset ℕ).powerset)).sup fun A => y t fun i => (A i).val
  let d (x : ℕ) := (Set.finite_range (fun t : T x => bound x t.val)).toFinset.sup id
  let H (x : ℕ) := x^2 + x + d x + 1
  refine ⟨H, fun x => by unfold H; omega, fun t S good gaps => ?_⟩
  obtain ⟨x,gap,ok,hx⟩ := (gaps.and_eventually (good.and (eventually_ge_atTop (e t)))).exists
  have le : y t (fun i => cut x (S i)) ≤ H x := by
    let A : Fin (arity t) → ↥(Iic x : Finset ℕ).powerset := fun i =>
      ⟨cut x (S i), mem_powerset.mpr (filter_subset _ _)⟩
    have a : y t (fun i => cut x (S i)) ≤ bound x t :=
      le_sup (f := fun B : Fin (arity t) → ↥(Iic x : Finset ℕ).powerset =>
        y t (fun i => (B i).val)) (mem_univ A)
    have b : bound x t ≤ d x := by
      unfold d
      apply le_sup (f := id) (b := bound x t)
      simp only [Set.Finite.mem_toFinset]
      exact ⟨⟨t,hx⟩,rfl⟩
    unfold H
    omega
  refine hy t _ S (fun i p hp => ?_) ok
  rw [mem_cut]
  exact ⟨fun h => ⟨le_of_not_gt fun h' => (gap i p h h').not_ge (hp.trans le),h⟩, And.right⟩

end CandidateI.InfinitePrimes
