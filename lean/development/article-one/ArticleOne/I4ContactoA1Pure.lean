import ArticleOne.I4BaseFaceSupport
import ArticleOne.I4BaseFaceFunctional
import ArticleOne.I4ContactoAffinePlace
import ArticleOne.I4ContactoTwoPrimeSupport

open ArticleI ArticleI.Manuscript I4Contacto Finset
open scoped Classical
namespace I4Contacto.PureA1
noncomputable section

variable {S : Alphabet} {I : Type} [Fintype I] {f : I → Series} {α : K}

/-- Pass from the pure two-prime estimate to the complex rank and ideal
of the original list. -/
theorem specializesOfTwoPrimeSupport (hs : PrimeSet S)
    (sol : ∀ i, SolutionOn S (f i)) (hx : InDisc α)
    {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (ne : p ≠ q)
    {c loss : ℝ} (pc : 0 < c) (a : ∀ i, Effective.Data S (f i))
    (cover : Angles.TwoPrimeSupport p q c loss (Effective.support a)) :
    Specializes f α := by
  obtain ⟨s,h⟩ := Angles.twoPrimeLocalDependent hs sol embed hx.1 hx.2 hp hq ne pc a cover
  obtain ⟨L,field,contains⟩ := commonField s
  let _ : NumberField L := field
  obtain ⟨rankAndIdeal,_⟩ := h L contains 1 (Or.inr rfl) (Extension.complex embed L)
  exact ⟨fun i => converges (sol i),values51 embed α f,hasValues51 hs sol embed hx.2,rankAndIdeal⟩

private theorem containedInPrimePair (hs : PrimeSet S) (size : S.card ≤ 2) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ S ⊆ ({p,q} : Alphabet) := by
  by_cases two : S.card = 2
  · obtain ⟨p,q,ne,rfl⟩ := card_eq_two.mp two
    exact ⟨p,q,hs _ (mem_insert_self _ _),hs _ (by simp),ne,Subset.rfl⟩
  by_cases one : S.card = 1
  · obtain ⟨p,rfl⟩ := card_eq_one.mp one
    obtain ⟨q,le,hq⟩ := Nat.exists_infinite_primes (p+1)
    exact ⟨p,q,hs _ (mem_singleton_self _),hq,by omega,by simp⟩
  rw [card_eq_zero.mp (show S.card = 0 by omega)]
  exact ⟨2,3,Nat.prime_two,Nat.prime_three,by decide,empty_subset _⟩

/-- All solutions over an alphabet of size at most two satisfy the support
test for the pure two-prime estimate. The alphabet for the effective rows
may also contain the seed dilations. -/
theorem specializesSmall (hs : PrimeSet S) (size : S.card ≤ 2)
    (sol : ∀ i, SolutionOn S (f i)) (hx : InDisc α) : Specializes f α := by
  obtain ⟨p,q,hp,hq,ne,pair⟩ := containedInPrimePair hs size
  let P : Alphabet := {p,q}
  have hP : PrimeSet P := by
    intro b hb
    rcases mem_insert.mp hb with rfl | hb
    · exact hp
    · rwa [mem_singleton.mp hb]
  obtain ⟨T,sub,ht,pad,data,U,ts,read⟩ := I4Base.PrintedFace.effectiveData hs hP sol
  let pT : T := ⟨p,pad (mem_insert_self _ _)⟩
  let qT : T := ⟨q,pad (by simp [P])⟩
  have nT : pT ≠ qT := fun e => ne (congrArg Subtype.val e)
  obtain ⟨loss,covered⟩ := I4Base.PrintedFace.pairCover ht nT sub pair data U read
  have pure := (Angles.twoPrimeSupport_iff_emptyRays
    (fun j : Fin 0 => j.elim0 : Fin 0 → Expn T)).mpr covered
  exact specializesOfTwoPrimeSupport ht ts hx hp hq ne (by norm_num : (0 : ℝ) < 1) data pure

/-- The opening theorem A(1) from the pure packing and §4 contact proofs. -/
theorem first : I4Base.A1 := by
  intro S hs size α hx I _ f sol
  exact ⟨specializesSmall hs size sol hx,I4Base.PrintedFace.functionalDegree hs sol⟩

end
end I4Contacto.PureA1
