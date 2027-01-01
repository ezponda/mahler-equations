import CandidateI.Thin.PacketClasses

/-!
# Lemma `thincomp`, the printed claim: shifting packets

Article I-R9, proof of Lemma `thincomp`(i) (`paper/thin.tex`). Under the hypotheses of
`packet_closed` (packets have diameter `< eG ≤ G/2`), a common shift `s` with `a, b, a+s, b+s ∈ 𝒫`
preserves the packet relation: `a+s ∼ b+s` iff `a ∼ b`. This is the class form of "the packet of
`n + e` depends only on the packet of `n` and on `e`".
-/

set_option autoImplicit false

namespace CandidateI.Thin

theorem near_of_eqvGen {P : Set ℝ} {G e : ℝ} (hG : 0 ≤ G) (he : e ≤ 1 / 2)
    (h : ∀ a ∈ P, ∀ b ∈ P, |a - b| ≤ G → |a - b| < e * G) {a b : ℝ}
    (hab : Relation.EqvGen (near P G) a b) : a = b ∨ |a - b| ≤ G := by
  rcases packet_closed hG he h hab with h1 | ⟨_, _, h2⟩
  · exact Or.inl h1
  · refine Or.inr (le_trans h2.le ?_)
    nlinarith [mul_nonneg (sub_nonneg.mpr he) hG]

/-- **Shifted packets.** -/
theorem packet_shift {P : Set ℝ} {G e : ℝ} (hG : 0 ≤ G) (he : e ≤ 1 / 2)
    (h : ∀ a ∈ P, ∀ b ∈ P, |a - b| ≤ G → |a - b| < e * G) {a b s : ℝ} (ha : a ∈ P)
    (hb : b ∈ P) (has : a + s ∈ P) (hbs : b + s ∈ P) :
    Relation.EqvGen (near P G) (a + s) (b + s) ↔ Relation.EqvGen (near P G) a b := by
  constructor
  · intro hs
    rcases near_of_eqvGen hG he h hs with h1 | h1
    · rw [add_right_cancel h1]
      exact Relation.EqvGen.refl b
    · refine Relation.EqvGen.rel a b ⟨ha, hb, ?_⟩
      rwa [show a + s - (b + s) = a - b by ring] at h1
  · intro h0
    rcases near_of_eqvGen hG he h h0 with h1 | h1
    · rw [h1]
      exact Relation.EqvGen.refl (b + s)
    · refine Relation.EqvGen.rel (a + s) (b + s) ⟨has, hbs, ?_⟩
      rwa [show a + s - (b + s) = a - b by ring]

end CandidateI.Thin
