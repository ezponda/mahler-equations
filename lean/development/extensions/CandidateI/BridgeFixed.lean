import ArticleOne.I4ContactoOrder
import ArticleOne.I4BaseOperators

/-!
# Proposition 5.2 (`fixedspace`) as printed

Article I, `orders.tex`, Proposition `fixedspace`: for `p ∈ T` the bound of Theorem `fixedorder`
holds for every list whose classes are independent and lie in `I_p` (classes fixed by the
rotations `g_ξ`, `ξ ∈ μ_{p^∞}`), with `C_d` depending only on `S`, the representatives and `d`.
From the stable `I4Contacto.fixedAlphabet` (`FixedContact S p`), with `F_B` a solution
(`I4Base.Operators.solutions`) and "the class of `F_B` is fixed by `g`" read as
`cl (g F_B) = cl F_B`, which is membership in `fixedMod p` (`Submodule.Quotient.eq`).
Difference: the list is over `S` with `p ∈ S`; a list whose reduced denominators use only
`T ⊆ S` with `p ∈ T` is such a list, so the printed case `T` is included.
-/

set_option autoImplicit false
open ArticleI ArticleI.Manuscript I4Base.Operators
open scoped Classical

namespace CandidateI.BridgeFixed
noncomputable section

variable {S : Alphabet}

theorem mem_fixedMod_iff {p : ℕ} (f : Series) :
    f ∈ fixedMod p ↔ ∀ g : Rot p, cl (rotate g f) = cl f := by
  constructor
  · intro h g
    exact (Submodule.Quotient.eq rational).mpr (h g)
  · intro h g
    exact (Submodule.Quotient.eq rational).mp (h g)

/-- **Proposition 5.2 (`fixedspace`) as printed.** -/
theorem fixedspace_printed (hs : PrimeSet S) {p : ℕ} (hp : p ∈ S) {L : Labels} {I : Type}
    [Fintype I] (B : I → L → RowRing S) (reg : ∀ i j, RegularOperator S (B i j))
    (li : LinearIndependent K (cl ∘ fun i => action hs (B i)))
    (fixed : ∀ i (g : Rot p), cl (rotate g (action hs (B i))) = cl (action hs (B i))) :
    contactList (fun i => action hs (B i)) :=
  I4Contacto.fixedAlphabet hs ⟨p, hp⟩ I (fun i => action hs (B i)) (solutions hs B reg) li
    fun i => (mem_fixedMod_iff _).mpr (fixed i)

end
end CandidateI.BridgeFixed
