import ArticleOne.I4BaseFaceSupport
import ArticleOne.I4BaseFaceFunctional
import ArticleOne.I4ContactoAffinePlace

noncomputable section
namespace I4Base.PrintedFace
open ArticleI ArticleI.Manuscript I4Contacto Finset
open scoped Classical

variable {S : Alphabet} {I : Type} [Fintype I] {f : I → Series} {α : K}

/-- The complex specialization of the two-prime face theorem, with the original
list and its original affine ideal. -/
theorem specializes {ι : Type} [Fintype ι] (hs : PrimeSet S)
    (sol : ∀ i, SolutionOn S (f i)) (hx : InDisc α)
    (base : ι → Expn S) (pos : ∀ i, 1 < index S (base i))
    {p q U : ℕ} (hp : p.Prime) (hq : q.Prime) (ne : p ≠ q)
    {c loss : ℝ} (pc : 0 < c) (a : ∀ i, Effective.Data S (f i))
    (cover : Angles.FaceSupport base p q c loss U (Effective.support a)) :
    Specializes f α := by
  obtain ⟨s,h⟩ := Angles.faceLocalDependent hs sol embed hx.1 hx.2 base pos hp hq ne pc a cover
  obtain ⟨L,inst,contains⟩ := I4Contacto.commonField s
  let _ : NumberField L := inst
  obtain ⟨rank,_⟩ := h L contains 1 (Or.inr rfl) (Extension.complex embed L)
  exact ⟨fun i => converges (sol i),values51 embed α f,hasValues51 hs sol embed hx.2,rank⟩

private theorem containedInPair (hs : PrimeSet S) (size : S.card ≤ 2) :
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

/-- A(1) by §§4–6. The denominator is chosen in the original alphabet before
enlarging it by two distinct face primes and all the dilations of the seeds. -/
theorem specializesSmall (hs : PrimeSet S) (size : S.card ≤ 2)
    (sol : ∀ i, SolutionOn S (f i)) (hx : InDisc α) : Specializes f α := by
  obtain ⟨p,q,hp,hq,ne,cover⟩ := containedInPair hs size
  let P : Alphabet := {p,q}
  have hP : PrimeSet P := by
    intro b hb
    rcases mem_insert.mp hb with rfl | hb
    · exact hp
    · rwa [mem_singleton.mp hb]
  obtain ⟨T,sub,ht,pad,data,U,ts,read⟩ := effectiveData hs hP sol
  let pT : T := ⟨p,pad (mem_insert_self _ _)⟩
  let qT : T := ⟨q,pad (by simp [P])⟩
  have nT : pT ≠ qT := fun e => ne (congrArg Subtype.val e)
  obtain ⟨loss,covered⟩ := pairCover ht nT sub cover data U read
  exact specializes ht ts hx (fun j : Fin 0 => j.elim0) (fun j => j.elim0)
    hp hq ne (by norm_num : (0 : ℝ) < 1) data covered

theorem first : A1 := by
  intro S hs size α hx I _ f sol
  exact ⟨specializesSmall hs size sol hx,functionalDegree hs sol⟩

end I4Base.PrintedFace
