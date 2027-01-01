import Lattices.Bridge
import Lattices.Change
import Mathlib.Tactic.FieldSimp
/-! An annulus form of the selection. The stage theorem has no decidability
assumption on equality of the records. The construction of computable names
and the dovetailing implementation are external to this Lean file. -/
noncomputable section
namespace ShortB
open scoped Classical
open MvPolynomial Filter Topology

/-- At each finite stage the records are independent of the next prime. -/
theorem stage {ι : Type} (s : Finset ι) (value : ι → ℂ) (scale : ι → ℝ)
    (pos : ∀ i ∈ s, 0 < scale i) (small : ∀ i ∈ s, scale i < 1)
    (L U : ι → ℝ) (low : ∀ i ∈ s, 0 < L i) (B : ℕ) :
    ∃ p : ℕ, B < p ∧ p.Prime ∧ ∀ i ∈ s,
      ‖value i‖ < L i * scale i ^ p ∨ U i * scale i ^ p < ‖value i‖ := by
  have good : ∀ᶠ p : ℕ in atTop, ∀ i ∈ s,
      ‖value i‖ < L i * scale i ^ p ∨ U i * scale i ^ p < ‖value i‖ := by
    refine (Finset.eventually_all s).mpr ?_
    intro i hi
    by_cases h : value i = 0
    · exact Eventually.of_forall fun p => Or.inl (by
        rw [h,norm_zero]
        exact mul_pos (low i hi) (pow_pos (pos i hi) _))
    · have e := (tendsto_pow_atTop_nhds_zero_of_lt_one (pos i hi).le
        (small i hi)).const_mul (U i)
      rw [mul_zero] at e
      filter_upwards [e.eventually_lt_const (norm_pos_iff.mpr h)] with p hp
      exact Or.inr hp
  obtain ⟨m,hm⟩ := eventually_atTop.mp good
  obtain ⟨p,hp,pr⟩ := Nat.exists_infinite_primes (max m (B+1))
  exact ⟨p,by omega,pr,hm p (by omega)⟩

variable {ι E : Type} [Fintype ι] [Field E] [Algebra E ℂ]

/-- Every fixed polynomial and every fixed integer annulus is eventually
tested on genuine prefixes. It is enough to state this after denominators
have been cleared, since they are fixed nonzero scalars. -/
def Tested (E : Type) [Field E] [Algebra E ℂ] (a : ℕ → ι → ℂ) (t : ℕ → ℂ) : Prop :=
  ∀ (P : MvPolynomial ι E) (d m : ℕ), 0 < d → 0 < m →
  ∀ᶠ k in atTop, ‖aeval (a k) P‖ < (m:ℝ)⁻¹ * ‖t k‖^d ∨
    (m:ℝ) * ‖t k‖^d < ‖aeval (a k) P‖

/-- A Taylor error of order at least d+1 suffices at every fixed d.
All constants may depend on the coordinate and on d. -/
def Remainders (x : ι → ℂ) (v : ℕ → ι → E) (a : ℕ → ι → ℂ) (t : ℕ → ℂ) : Prop :=
  ∀ d : ℕ, 0 < d → ∀ i, ∃ C : ℝ, ∀ᶠ k in atTop,
    ‖strip (a k) v (t k) (d+1) i - x i‖ ≤ C * ‖t k‖^(d+1)

def traceOfBounds {x : ι → ℂ} {v : ℕ → ι → E} {a : ℕ → ι → ℂ} {t : ℕ → ℂ}
    (hn : ∀ k, t k ≠ 0) (ht : Tendsto t atTop (𝓝 0))
    (hr : Remainders x v a t) (ha : Tested E a t) : Trace x v where
  a := a
  t := t
  nz := hn
  small := ht
  response := by
    intro d hd i
    obtain ⟨C,hC⟩ := hr d hd i
    rw [← tendsto_sub_nhds_zero_iff, tendsto_zero_iff_norm_tendsto_zero]
    have z := ht.norm.const_mul C
    rw [norm_zero,mul_zero] at z
    refine squeeze_zero' (Eventually.of_forall fun k => norm_nonneg _) ?_ z
    filter_upwards [hC] with k hk
    have eq : (strip (a k) v (t k) d i - x i) / (-(t k)^d) -
        algebraMap E ℂ (v d i) =
        (strip (a k) v (t k) (d+1) i - x i) / (-(t k)^d) := by
      simp only [strip,line]
      have ne := hn k
      field_simp
      ring
    rw [eq,norm_div,norm_neg,norm_pow,div_le_iff₀ (pow_pos (norm_pos_iff.mpr (hn k)) d)]
    refine hk.trans_eq ?_
    ring
  gap := by
    intro P d hd l u hl
    obtain ⟨m,hm⟩ := exists_nat_gt (max (l⁻¹) u)
    have h2 : (0:ℝ) < m := (lt_max_of_lt_left (inv_pos.mpr hl)).trans hm
    have h3 : (m:ℝ)⁻¹ < l := (inv_lt_comm₀ h2 hl).mpr ((le_max_left _ _).trans_lt hm)
    have h4 : u < (m:ℝ) := (le_max_right _ _).trans_lt hm
    filter_upwards [ha P d m hd (by exact_mod_cast h2)] with k hk
    have pos := pow_pos (norm_pos_iff.mpr (hn k)) d
    rw [norm_div,norm_neg,norm_pow]
    rcases hk with h | h
    · exact Or.inl (((div_lt_iff₀ pos).mpr h).trans h3)
    · exact Or.inr (h4.trans ((lt_div_iff₀ pos).mpr h))

/-- Common interface between the two independent germ proofs and transfer. -/
theorem from_bounds [CharZero E] {x : ι → ℂ} {I : ι → Set ℕ} {n : ι → ℕ}
    (li : LinearIndependent E (fun i => column E (I i) (n i)))
    (data : ∀ j, ∃ (J : Set ι) (a : ℕ → ι → ℂ) (t : ℕ → ℂ), j ∈ J ∧
      (∀ k, t k ≠ 0) ∧ Tendsto t atTop (𝓝 0) ∧
      Remainders x (row (fun i => column E (I i) (n i)) J) a t ∧ Tested E a t) :
    AlgebraicIndependent E x := by
  apply transfer li
  · intro i
    simp [column]
  · intro j
    obtain ⟨J,a,t,hj,hn,ht,hr,ha⟩ := data j
    exact ⟨J,hj,⟨traceOfBounds hn ht hr ha⟩⟩

end ShortB
