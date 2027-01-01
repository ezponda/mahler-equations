import Lattices.Selection
/-! One reserve for all finite lists at all specified marks. This module
proves classical existence. Computable selection is discussed in the report. -/
noncomputable section
namespace ShortB
open scoped Classical
open Filter Topology MvPolynomial

variable {E : Type} [Field E] [Algebra E ℂ]

abbrev Job (E : Type) [Field E] :=
  Σ w : ℕ, ℕ × (Fin w → Finset ℕ) × (Fin w → ℕ) × MvPolynomial (Fin w) E × ℕ × ℕ

omit [Algebra E ℂ] in
lemma jobs [Countable E] : ∃ f : ℕ → Job E, Function.Surjective f := by
  let : ∀ w, Countable (MvPolynomial (Fin w) E) := fun w => by
    let : Countable (Fin w →₀ ℕ) := (Finsupp.graph_injective _ _).countable
    apply Function.Injective.countable (f := fun p : MvPolynomial (Fin w) E =>
      (AddMonoidAlgebra.coeff p).graph)
    intro a b h
    exact MvPolynomial.ext _ _ fun l => DFunLike.congr_fun
      (Finsupp.graph_injective (Fin w →₀ ℕ) E h) l
  let : Nonempty (Job E) := ⟨⟨1,0,fun _ => ∅,fun _ => 1,0,0,0⟩⟩
  exact exists_surjective_nat _

def background {k : ℕ} (a : Fin k → ℕ) (B : Finset ℕ) (b : Fin k → Bool) : Set ℕ :=
  (B : Set ℕ) ∪ {q | ∃ l, b l = true ∧ a l = q}

variable (z : ℕ → ℂ) (s : ℕ → Job E)
abbrev Mask (k : ℕ) := Σ j : Fin (k+1), Fin (s j.val).1 → Fin k → Bool

def recVal {k : ℕ} (a : Fin k → ℕ) (i : Mask s k) : ℂ :=
  let u := (s i.1.val).2
  aeval (vals (fun l => background a (u.2.1 l) (i.2 l)) u.2.2.1 (z u.1)) u.2.2.2.1

def factor {k : ℕ} (i : Mask s k) : ℝ :=
  let u := (s i.1.val).2
  ‖z u.1‖ ^ (u.2.2.2.2.1 + 1)

def sizeM {k : ℕ} (i : Mask s k) : ℝ := ((s i.1.val).2.2.2.2.2.2 + 1 : ℕ)

def good (k : ℕ) (a : Fin k → ℕ) (p : ℕ) : Prop :=
  k * Finset.univ.sup a < p ∧ p.Prime ∧ ∀ i : Mask s k,
   ‖recVal z s a i‖ < (sizeM s i)⁻¹ * factor z s i ^ p ∨
      sizeM s i * factor z s i ^ p < ‖recVal z s a i‖

variable (nz : ∀ j, z j ≠ 0) (lt : ∀ j, ‖z j‖ < 1)
include nz lt in
lemma pick (k : ℕ) (a : Fin k → ℕ) : ∃ p, good z s k a p := by
  obtain ⟨p,h,pr,hg⟩ := stage Finset.univ (recVal z s a) (factor z s)
    (fun _ _ => pow_pos (norm_pos_iff.mpr (nz _)) _)
    (fun _ _ => pow_lt_one₀ (norm_nonneg _) (lt _) (Nat.succ_ne_zero _))
    (fun i => (sizeM s i)⁻¹) (sizeM s) (by intros; unfold sizeM; positivity)
    (k * Finset.univ.sup a)
  exact ⟨p,h,pr,fun i => hg i (Finset.mem_univ _)⟩

include nz lt in
lemma sequence_exists : ∃ p : ℕ → ℕ, ∀ k, good z s k (fun i => p i.val) (p k) := by
  let f : (k : ℕ) → ((j : ℕ) → j < k → ℕ) → ℕ :=
    fun k a => (pick z s nz lt k (fun i => a i.val i.isLt)).choose
  refine ⟨Nat.strongRec (motive := fun _ => ℕ) f,fun k => ?_⟩
  conv_rhs => rw [Nat.strongRec_eq f k]
  exact (pick z s nz lt k _).choose_spec

lemma read_bits {p : ℕ → ℕ} (mono : StrictMono p) (I : Set ℕ)
    (ok : allowed p I) (k : ℕ) :
    background (fun l : Fin k => p l.val) ok.2.toFinset
      (fun l => decide (p l.val ∈ I)) = prior p I k := by
  ext q
  simp only [background,prior,Set.mem_union,Set.mem_ofPred,Finset.mem_coe,
    Set.Finite.mem_toFinset,decide_eq_true_eq,Set.mem_sdiff,Set.mem_image,Set.mem_Ici]
  constructor
  · rintro (⟨h,h'⟩|⟨l,h,rfl⟩)
    · exact ⟨h,fun ⟨j,_,hj⟩ => h' ⟨j,hj⟩⟩
    · exact ⟨h,fun ⟨j,hj,he⟩ => l.isLt.not_ge ((mono.injective he) ▸ hj)⟩
  · rintro ⟨h,h'⟩
    by_cases c : q ∈ Set.range p
    · obtain ⟨j,rfl⟩ := c
      exact Or.inr ⟨⟨j,lt_of_not_ge fun g => h' ⟨j,g,rfl⟩⟩,h,rfl⟩
    · exact Or.inl ⟨h,c⟩

def hits {k : ℕ} (a : Fin k → ℕ) (p : ℕ) (t : Job E) : Prop :=
  ∀ b : Fin t.1 → Fin k → Bool,
    let u := t.2
    let x := aeval (vals (fun l => background a (u.2.1 l) (b l)) u.2.2.1 (z u.1)) u.2.2.2.1
    let m : ℝ := ((u.2.2.2.2.2 + 1) : ℕ)
    let r := ‖z u.1‖ ^ (u.2.2.2.2.1 + 1)
    ‖x‖ < m⁻¹ * r ^ p ∨ m * r ^ p < ‖x‖

lemma all_tests (sur : Function.Surjective s) {p : ℕ → ℕ} (mono : StrictMono p)
    (hg : ∀ k, good z s k (fun i => p i.val) (p k))
    (r w : ℕ) (I : Fin w → Set ℕ) (n : Fin w → ℕ) (ok : ∀ i, allowed p (I i)) :
    Tested E (fun k => vals (fun i => prior p (I i) k) n (z r))
      (fun k => (z r)^(p k)) := by
  intro P d m hd hm
  obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  obtain ⟨j,hj⟩ := sur ⟨w,r,fun i => (ok i).2.toFinset,n,P,d,m⟩
  filter_upwards [eventually_ge_atTop j] with k hk
  have h : hits z (fun l : Fin k => p l.val) (p k) (s j) :=
    fun b => (hg k).2.2 ⟨⟨j,by omega⟩,b⟩
  rw [hj] at h
  dsimp only [hits] at h
  have g := h (fun i (l : Fin k) => decide (p l.val ∈ I i))
  have eq := funext (fun i => read_bits mono (I i) (ok i) k)
  rw [eq] at g
  rw [norm_pow,← pow_mul,Nat.mul_comm, pow_mul]
  exact g

/-- Both clauses, stated on arbitrary finite lists. The countable E is
fixed before p, and can contain every prescribed coefficient field. -/
def Both (E : Type) [Field E] [Algebra E ℂ] (p : ℕ → ℕ) (u : ℂ) : Prop :=
  (∀ (w : ℕ) (I : Fin w → Set ℕ), (∀ i, allowed p (I i)) →
    (∀ i j, i ≠ j → ∃ q : ℕ, q.Prime ∧ ¬(q ∈ I i ↔ q ∈ I j)) →
      AlgebraicIndependent E (fun i => value (I i) 1 u)) ∧
  (∀ (I : Set ℕ), allowed p I → ∀ (w : ℕ) (n : Fin w → ℕ),
    (∀ i, 0 < n i) → Function.Injective n →
      AlgebraicIndependent E (fun i => value I 1 (u^(n i))))

include nz lt in
theorem simultaneous [CharZero E] [Countable E] :
    ∃ p : ℕ → ℕ, StrictMono p ∧ (∀ k, (p k).Prime) ∧ ∀ r, Both E p (z r) := by
  obtain ⟨f,sur⟩ := jobs (E := E)
  obtain ⟨p,hg⟩ := sequence_exists z f nz lt
  have pr : ∀ k, (p k).Prime := fun k => (hg k).2.1
  have growth : ∀ k, (k+1)*p k < p (k+1) := by
    intro k
    exact lt_of_le_of_lt (Nat.mul_le_mul_left _
      (Finset.le_sup (f := fun i : Fin (k+1) => p i.val)
        (Finset.mem_univ (⟨k,by omega⟩ : Fin (k+1))))) (hg (k+1)).1
  have mono : StrictMono p := strictMono_nat_of_lt_succ fun k =>
    lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (Nat.succ_pos k)) (growth k)
  refine ⟨p,mono,pr,fun r => ⟨?_,?_⟩⟩
  · intro w I ok sep
    exact independence_of_tests (nz r) (lt r) pr mono growth I (fun _ => 1) ok
      (distinct_labels I sep) (all_tests z f sur mono hg r w I _ ok)
  · intro I ok w n pos inj
    have h := independence_of_tests (nz r) (lt r) pr mono growth (fun _ => I) n
      (fun _ => ok) (distinct_powers (K := E) I n pos inj)
      (all_tests z f sur mono hg r w _ _ (fun _ => ok))
    have eq : vals (fun _ => I) n (z r) = fun i => value I 1 ((z r)^(n i)) :=
      funext fun i => value_dilate I (pos i) _
    rwa [eq] at h

end ShortB
