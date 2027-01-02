import MahlerEquations.ArticleI.ExternalInputs
import ArticleOne.I4ContactoStrictDependent
import Common
open ArticleI ArticleI.Manuscript I4Contacto I4Contacto.Effective Filter Real
namespace II212
theorem single [ExternalInput.Evertse] {I : Type} [Fintype I] {S : Alphabet} {α : K}
    (a : Family S I) (p : S) (L : ℕ) (hp : 1 < p.val) (hl : p.val ≤ L)
    (words : ∀ e : Expn S, operatorSupport a (index S e) → 1 < index S e →
      ∃ k : ℕ, k ≤ e p ∧ index S e ≤ L^k)
    (φ : K →+* ℂ) (nz : α ≠ 0) (lt : ‖φ α‖ < 1) :
    ∃ s : Constants, ∀ (E : IntermediateField ℚ K) [NumberField E], (s : Set K) ⊆ E →
    ∀ η : ℝ, η = 0 ∨ η = 1 → Extension φ E η → StrictLocalBound φ a.series α := by
  classical
  have P := log_pos (show (1:ℝ) < p.val by exact_mod_cast hp)
  have H := log_le_log (by exact_mod_cast (show 0 < p.val by omega) : (0:ℝ) < p.val) (show (p.val:ℝ) ≤ L by exact_mod_cast hl)
  have D := P.trans_le H
  let b : Unit → S → ℝ := fun _ r => if r = p then log p.val / log L else 0
  have M (i : Unit) : mass (b i) = log p.val / log L := by simp [Effective.mass,b]
  refine strictLocalDependent (b := b) a (fun i r => ?_) (fun i => ?_) ?_ ?_ φ nz lt
  · unfold b
    split
    · exact (div_pos P D).le
    · exact le_rfl
  · rw [M i]
    exact (div_le_one D).mpr H
  · simpa [M] using (sub_lt_self (1:ℝ) (div_pos P D))
  · intro e he ht x hx
    refine ⟨(),fun r => ge_of_tendsto (tendsto_pi_nhds.mp hx r) ?_⟩
    filter_upwards [ht.eventually (eventually_gt_atTop 1)] with n hn
    simp only [b]
    split
    · next eq =>
        subst r
        obtain ⟨k,hk,hb⟩ := words _ (he n) hn
        unfold direction
        exact Common.share hp hl hn hk hb
    · exact (bounded a.primes (e n)).1 r

end II212
