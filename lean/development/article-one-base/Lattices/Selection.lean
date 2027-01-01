import Lattices.Prefix
/-! Reduction from the selected finite tests at one mark to both B claims,
including the quantifier over all infinite almost-subsets after selection. -/
noncomputable section
namespace ShortB
open scoped Classical
open Filter Topology
variable {ι E : Type} [Fintype ι] [Field E] [Algebra E ℂ]

def prior (p : ℕ → ℕ) (I : Set ℕ) (k : ℕ) := I \ (p '' Set.Ici k)
def allowed (p : ℕ → ℕ) (I : Set ℕ) :=
  I.Infinite ∧ (I \ Set.range p).Finite

lemma recurring (I : ι → Set ℕ) (p : ℕ → ℕ) (mono : StrictMono p)
    (j : ι) (h : allowed p (I j)) :
    ∃ (J : Set ι) (φ : ℕ → ℕ), j ∈ J ∧ StrictMono φ ∧
        ∀ k i, p (φ k) ∈ I i ↔ i ∈ J := by
  classical
  have f : ∃ᶠ k in atTop, ∃ J : Set ι, j ∈ J ∧ ∀ i, p k ∈ I i ↔ i ∈ J := by
    refine frequently_atTop.mpr ?_
    intro k
    obtain ⟨r,⟨hr,hn⟩,gt⟩ := (h.1.sdiff h.2).exists_gt (p k)
    obtain ⟨l,rfl⟩ : r ∈ Set.range p := by
      by_contra e
      exact hn ⟨hr,e⟩
    exact ⟨l,(mono.lt_iff_lt.mp gt).le,{i | p l ∈ I i},hr,fun _ => Iff.rfl⟩
  obtain ⟨J,g⟩ := frequently_exists.mp f
  obtain ⟨φ,m,b⟩ := extraction_of_frequently_atTop g
  exact ⟨J,φ,(b 0).1,m,fun k => (b k).2⟩

lemma prior_bits {p : ℕ → ℕ} (mono : StrictMono p) {k q : ℕ}
    (lt : q < p (k+1)) (I : Set ℕ) :
    q ∈ prior p I k ↔ q ∈ I \ {p k} := by
  refine and_congr_right fun _ => not_congr ?_
  constructor
  · rintro ⟨l,hl,rfl⟩
    have le : k ≤ l := hl
    have hi := mono.lt_iff_lt.mp lt
    exact congrArg p (show l = k by omega)
  · intro h
    exact ⟨k,Set.mem_Ici.mpr le_rfl,Eq.symm h⟩

theorem independence_of_tests [CharZero E] {z : ℂ} (nz : z ≠ 0) (lt : ‖z‖ < 1)
    {p : ℕ → ℕ} (pr : ∀ k, (p k).Prime) (mono : StrictMono p)
    (growth : ∀ k, (k+1)*p k < p (k+1))
    (I : ι → Set ℕ) (n : ι → ℕ) (ok : ∀ i, allowed p (I i))
    (li : LinearIndependent E (fun i => column E (I i) (n i)))
    (test : Tested E (fun k => vals (fun i => prior p (I i) k) n z)
        (fun k => z^(p k))) : AlgebraicIndependent E (vals I n z) := by
  apply from_bounds li
  intro j
  obtain ⟨J,φ,hj,m,b⟩ := recurring I p mono j (ok j)
  let B := fun k i => prior p (I i) (φ k)
  refine ⟨J,fun k => vals (B k) n z,fun k => z^(p (φ k)),hj,
    fun k => pow_ne_zero _ nz,
    (tendsto_pow_atTop_nhds_zero_of_norm_lt_one lt).comp (mono.comp m).tendsto_atTop,
    remainders nz lt I n J B (p ∘ φ) (fun k => pr _) b ?_,?_⟩
  · intro D
    filter_upwards [m.tendsto_atTop.eventually (eventually_ge_atTop D)] with k h
    intro i q _ hq
    have g : D * p (φ k) ≤ (φ k+1)*p (φ k) := Nat.mul_le_mul_right _ (by omega)
    exact prior_bits mono (lt_of_lt_of_le hq (g.trans (growth _).le)) _
  · intro P d u hd hu
    exact m.tendsto_atTop.eventually (test P d u hd hu)

end ShortB
