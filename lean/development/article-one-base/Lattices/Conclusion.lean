import Lattices.Eliminate
import Lattices.Joint
noncomputable section
namespace Lattice
open ArticleI ShortB MvPolynomial
open scoped Classical

abbrev Label (p : ℕ → ℕ) := {I : Set ℕ // Primes I ∧ allowed p I}
abbrev Dilation := {n : ℕ // 0 < n}
def T (I : Set ℕ) (z : ℂ) := value I 1 z

def BAt (p : ℕ → ℕ) (α : K) :=
  AlgebraicIndependent (F α) (fun I : Label p => T I.val (embed α)) ∧
  ∀ I : Label p, AlgebraicIndependent (F α) (fun n : Dilation => T I.val (embed α ^ n.val))

def B (p : ℕ → ℕ) := ∀ b : ℕ, 2 ≤ b → BAt p (1 / (b:K))

def MixedAt (p : ℕ → ℕ) (α : K) :=
  ∀ (ι : Type) [Fintype ι] (I : ι → Set ℕ) (n : ι → ℕ),
    (∀ i, Primes (I i)) → (∀ i, allowed p (I i)) → (∀ i, 0 < n i) →
    ∀ S, Valid S I n →
    let y := fun i => T (I i) (embed α ^ n i)
    Algebra.trdeg (F α) (IntermediateField.adjoin (F α) (Set.range y)) =
      (classSum S I n : Cardinal) ∧
    RingHom.ker (aeval y : MvPolynomial ι (F α) →ₐ[F α] ℂ).toRingHom =
      Ideal.span (relations (F α) (table S I n))

variable {p : ℕ → ℕ} {α : K}
theorem at_mark (free : Free (F α) p (embed α)) : BAt p α := by
  constructor
  · apply algebraicIndependent_of_finite_type
    intro s hs
    let : Fintype s := hs.fintype
    apply free s (fun i => i.val.val) (fun _ => 1) (fun i => i.val.property.2)
      (fun _ => one_pos)
    apply distinct_labels
    intro i j ne
    have neq : i.val.val ≠ j.val.val := fun h => ne (Subtype.ext (Subtype.ext h))
    obtain ⟨q,hq⟩ := not_forall.mp (mt Set.ext neq)
    refine ⟨q,?_,hq⟩
    by_cases h : q ∈ i.val.val
    · exact i.val.property.1 _ h
    · exact j.val.property.1 q (by tauto)
  · intro I
    apply algebraicIndependent_of_finite_type
    intro s hs
    let : Fintype s := hs.fintype
    let n : s → ℕ := fun i => i.val.val
    have pos : ∀ i, 0 < n i := fun i => i.val.property
    have inj : Function.Injective n := fun i j h => Subtype.ext (Subtype.ext h)
    have h := free s (fun _ => I.val) n (fun _ => I.property.2) pos
      (distinct_powers _ _ pos inj)
    have eq : vals (fun _ => I.val) n (embed α) =
        fun i => T I.val (embed α ^ n i) := funext fun i => value_dilate _ (pos i) _
    rw [eq] at h
    exact h

theorem eq23 (ha : InDisc α) (free : Free (F α) p (embed α)) : MixedAt p α := by
  intro ι ft I n pr ok pos S good
  dsimp only
  have eq : (fun i => T (I i) (embed α ^ n i)) = vals I n (embed α) :=
    funext fun i => (value_dilate _ (pos i) _).symm
  rw [eq,← rank_table]
  apply eliminate
  · intro c hc
    exact eval_kills I n ha.2 c ((table_iff good pr c).mpr hc)
  · intro J f a li
    have h := pack_independent (fun c => (table_iff good pr c).mp) a li
    apply free J (I ∘ a) (n ∘ a) (fun j => ok _) (fun j => pos _)
    exact extend_columns (I := I ∘ a) (n := n ∘ a) h

def Article (p : ℕ → ℕ) :=
  StrictMono p ∧ (∀ k, (p k).Prime) ∧ B p ∧
    ∀ α : K, InDisc α → BAt p α ∧ MixedAt p α

theorem finish (strict : StrictMono p) (pr : ∀ k, (p k).Prime)
    (free : ∀ α : K, InDisc α → Free (F α) p (embed α)) : Article p :=
  ⟨strict,pr,fun _ hb => at_mark (free _ (reciprocal hb)),
    fun _ ha => ⟨at_mark (free _ ha),eq23 ha (free _ ha)⟩⟩

/-- All conclusions over the exact coefficient field, with no effectiveness assertion. -/
theorem classicalArticle : ∃ p, Article p := by
  obtain ⟨p,h,pr,free⟩ := Joint.classicalFree
  exact ⟨p,finish h pr free⟩

/-- This equality precludes the unrestricted product of the two label sets. -/
theorem triple {q : ℕ} {I : Set ℕ} (hq : q.Prime) (hi : q ∈ I) {z : ℂ} (hz : ‖z‖ < 1) :
    T I z = T (I \ {q}) z + T I (z^q) := by
  unfold T
  rw [← value_dilate I hq.pos z]
  unfold value
  rw [← Summable.tsum_add (summable_term _ _ hz) (summable_term _ _ hz)]
  apply tsum_congr
  intro j
  simp only [ShortB.term,remove_prime (K := ℂ) hq hi 1 j,one_mul,mul_add]
end Lattice
