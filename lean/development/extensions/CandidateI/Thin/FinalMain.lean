import CandidateI.Thin.FinalClose
import CandidateI.Thin.FinalRank
import CandidateI.Thin.FinalCount

/-!
# Theorem `thin` of Article I

* `transferBound`: the conclusion of Lemma `thintransfer` for every adapted list
  (`TransferBoundHypothesis`), with no hypothesis left. It joins `rankShape` (Proposition
  `thinrank` for the list), `seriesShape_of_count` (the truncated series), `countShape` (the first
  count of Lemma `shortmultiple`) and the order of choices `transferBound_of_shapes`.
* `thin_ac_proved`: assertions (a) and (c), with no hypothesis left.
* `thin_of_ev`: assertions (a), (b) and (c); the only input is Lemma `ev`
  (`MinimalSumsHypothesis`), which enters (b) alone.

The forms `transferBound_of_count`, `thin_ac_of_count` and `thin_of_count` take the first count
as the named hypothesis `FirstCountHypothesis`; `firstCount` proves it.
-/

set_option autoImplicit false

open ArticleI ArticleI.Manuscript

namespace CandidateI.Thin.Final

/-- **The first count of Lemma `shortmultiple`**, for every adapted list. -/
def FirstCountHypothesis : Prop :=
  ∀ (S : Alphabet) (hs : PrimeSet S) (L : Labels) (a r : ℕ) (B : Fin a ⊕ Fin r → L → RowRing S)
    (p : ℕ), Adapted hs p B → ∀ α : K, α ≠ 0 → CountShape hs B α

/-- **Lemma `thintransfer` for every adapted list**, from the first count. -/
theorem transferBound_of_count (count : FirstCountHypothesis) : TransferBoundHypothesis :=
  transferBound_of_shapes
    (fun _ hs _ _ _ _ _ hp ad _ xt htr _ hα => rankShape hs hp ad hα xt htr)
    fun S hs L a r B p ad α hα => seriesShape_of_count hs ad.regular (count S hs L a r B p ad α hα)

/-- **Theorem `thin`, (a) and (c)**, from the first count. -/
theorem thin_ac_of_count (count : FirstCountHypothesis) : Theorem92AC :=
  thin_ac (transferBound_of_count count)

/-- **Theorem `thin`**, from the first count and, for (b), Lemma `ev`. -/
theorem thin_of_count (count : FirstCountHypothesis)
    (hev : ∀ S : Alphabet, PrimeSet S → MinimalSumsHypothesis S) : Theorem92 :=
  thin (transferBound_of_count count) hev

/-- The first count holds. -/
theorem firstCount : FirstCountHypothesis :=
  fun _ hs _ _ _ B _ _ α _ => countShape hs B α

/-- **Lemma `thintransfer` for every adapted list.** -/
theorem transferBound : TransferBoundHypothesis :=
  transferBound_of_count firstCount

/-- **Theorem `thin`, (a) and (c).** -/
theorem thin_ac_proved : Theorem92AC :=
  thin_ac transferBound

/-- **Theorem `thin`**, (a), (b) and (c), from Lemma `ev`, which is used only for (b). -/
theorem thin_of_ev (hev : ∀ S : Alphabet, PrimeSet S → MinimalSumsHypothesis S) : Theorem92 :=
  thin transferBound hev

end CandidateI.Thin.Final
