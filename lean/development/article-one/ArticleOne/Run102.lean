import MahlerEquations.ArticleI.ExternalInputs
import ArticleOne.I4ContactoTwoPrimeLocal
import ArticleOne.I4ContactoTwoPrimeSupport
import ArticleOne.I4ContactoLocalAtPlace
import ArticleOne.I4BaseFaceA1
import ArticleOne.I4BaseFaceSupport
import ArticleOne.I4BaseFaceFunctional
import ArticleOne.I4BasePrimitiveScalar
import ArticleOne.I4BaseLiftCleared
import ArticleOne.I4R4Final

/-! Deductions for an earlier edition of Article I from the code of an earlier version.
Only inherited declarations are used; nothing here adds a hypothesis. -/

open ArticleI ArticleI.Manuscript I4Contacto Finset
open scoped Classical
noncomputable section

namespace I4Contacto.Run102

variable {E I : Type} [Field E] [NumberField E] [Fintype I] {S : Alphabet} {f : I → Series} {α : K}

private theorem primePair (hs : PrimeSet S) (size : S.card ≤ 2) :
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

/-- Theorem A(1) at any contracting place `v` of any number field, for any
embedding `φ` of `K` into the evaluation field of `v` with `‖φ α‖ < 1`:
rank, affine ideal and the fixed-degree bound of Theorem 8.1, and the
functional degree. Same route as `PureA1.specializesSmall`, with the
two-prime estimate at the place. -/
theorem firstAtPlace (hs : PrimeSet S) (size : S.card ≤ 2) (sol : ∀ i, SolutionOn S (f i))
    (v : I4Descenso.Place E) (φ : K →+* I4Descenso.evaluationField v)
    (nz : α ≠ 0) (lt : ‖φ α‖ < 1) :
    Angles.FaceLocalBound φ f α ∧ R1.functionalDegree f = ↑(classRank f) := by
  obtain ⟨p,q,hp,hq,ne,pair⟩ := primePair hs size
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
  exact ⟨Angles.twoPrimeLocalAtPlace ht ts v φ nz lt hp hq ne (by norm_num : (0 : ℝ) < 1) data pure,
    I4Base.PrintedFace.functionalDegree hs sol⟩

/-- Theorem 6.3 at the complex place, in the form of Theorem A. -/
theorem pairconesComplex [ExternalInput.Evertse] {ι : Type} [Fintype ι] {b : ι → S → ℝ} (a : Family S I)
    (pb : ∀ i p, 0 ≤ b i p) (le : ∀ i, Effective.mass (b i) ≤ 1)
    (strict : ∑ i, (1 - Effective.mass (b i)) < 1)
    (cov : Effective.LimitCover (operatorSupport a) b) (hx : InDisc α) :
    Specializes a.series α := by
  have sol := Effective.solutions a
  obtain ⟨s,h⟩ := Effective.strictLocalDependent a pb le strict cov embed hx.1 hx.2
  obtain ⟨L,inst,contains⟩ := I4Contacto.commonField s
  let _ : NumberField L := inst
  obtain ⟨rank,_⟩ := h L contains 1 (Or.inr rfl) (Extension.complex embed L)
  exact ⟨fun i => converges (sol i),values51 embed α a.series,hasValues51 a.primes sol embed hx.2,rank⟩

end I4Contacto.Run102

namespace I4Base.Run102
open ArticleI ArticleI.Manuscript MvPolynomial I4Base.PrimitiveSeeds
open scoped Classical Polynomial

variable {S : Alphabet} {L : Labels} {g : Series} {α : K}

theorem index_mapDomain {T S : Alphabet} (ι : T → S) (inj : Function.Injective ι)
    (val : ∀ t, (ι t : ℕ) = t) (a : T →₀ ℕ) : index S (a.mapDomain ι) = index T a := by
  unfold index
  symm
  apply Fintype.prod_of_injective ι inj
  · intro p hp
    rw [Finsupp.mapDomain_of_notMem_range _ _ hp, pow_zero]
  · intro t
    rw [Finsupp.mapDomain_apply_of_injective inj, val]

theorem applyOp_rename {T S : Alphabet} (ι : T → S) (inj : Function.Injective ι)
    (val : ∀ t, (ι t : ℕ) = t) (P : MvPolynomial T K) (f : Series) :
    applyOp S (rename ι P) f = applyOp T P f := by
  unfold applyOp
  rw [support_rename_of_injective inj,
    Finset.sum_image (fun a _ b _ h => Finsupp.mapDomain_injective inj h)]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [coeff_rename_mapDomain ι inj, index_mapDomain ι inj val]

private theorem classesOfSingleton (h : g ∉ rational) :
    LinearIndependent K (cl ∘ (fun _ : Unit => g)) :=
  linearIndependent_unique_iff.mpr fun eq => h ((Submodule.Quotient.mk_eq_zero rational).mp eq)

private theorem transcendentalOfSpecializes (sp : Specializes (fun _ : Unit => g) α)
    (h : g ∉ rational) : Transcendental K (germ g (embed α)) := by
  obtain ⟨_,y,values,_,ideal⟩ := sp
  rw [generatorsTrivial values (classesOfSingleton h)] at ideal
  have read : germ g (embed α) = y () := (values ()).tsum_eq
  rw [read]
  exact ((algebraicIndependent_iff_ker_eq_bot).mpr ideal).transcendental ()

/-- Corollary 2.3 when `P` involves at most two primes, at every point of the
disc, by the class-1 proof of Theorem A(1). The numerators may use more primes. -/
theorem scalarValueTwoPrimes (hs : PrimeSet S) {P : MvPolynomial S K} (hp : P ≠ 0)
    (A : L → MvPolynomial S K) (z : PowerSeries.constantCoeff g = 0)
    (eq : applyOp S P g = expression S L A) (hx : InDisc α) (two : P.vars.card ≤ 2) :
    ((∃ k : K, germ g (embed α) = embed k) ↔ g ∈ rational) ∧
      (g ∈ rational ↔ ∀ j, P ∣ A j) ∧
      ((¬ ∀ j, P ∣ A j) → Transcendental K (germ g (embed α))) := by
  let T : Alphabet := P.vars.map (Function.Embedding.subtype _)
  have hT : PrimeSet T := by
    intro p hp'
    obtain ⟨x,_,rfl⟩ := Finset.mem_map.mp hp'
    exact hs _ x.2
  have card : T.card ≤ 2 := by simpa [T] using two
  let ι : T → S := fun t => ⟨t.1, by
    obtain ⟨x,_,hx⟩ := Finset.mem_map.mp t.2
    rw [← hx]
    exact x.2⟩
  have inj : Function.Injective ι := fun a b h => Subtype.ext (congrArg (Subtype.val : S → ℕ) h)
  have range : (P.vars : Set S) ⊆ Set.range ι := fun x hx =>
    ⟨⟨x.1,Finset.mem_map.mpr ⟨x,hx,rfl⟩⟩,rfl⟩
  obtain ⟨P',hP'⟩ := exists_rename_eq_of_vars_subset_range P ι inj range
  have nz : P' ≠ 0 := by
    rintro rfl
    exact hp (by rw [← hP', map_zero])
  have op : applyOp T P' g = applyOp S P g := by
    rw [← hP']
    exact (applyOp_rename ι inj (fun _ => rfl) P' g).symm
  have solT : SolutionOn T g := ⟨hT,z,P',nz,op ▸ eq.symm ▸ expressionAllowed hs A⟩
  have sol : SolutionOn S g := ⟨hs,z,P,hp,eq.symm ▸ expressionAllowed hs A⟩
  have sp : Specializes (fun _ : Unit => g) α :=
    (I4R4Final.first T hT card α hx Unit (fun _ => g) (fun _ => solT)).1
  have rat := scalarRational hs hp z eq
  refine ⟨⟨?_,?_⟩,rat,fun nd => transcendentalOfSpecializes sp (mt rat.mp nd)⟩
  · rintro ⟨k,hk⟩
    by_contra nr
    have tr := transcendentalOfSpecializes sp nr
    rw [hk] at tr
    exact tr (isAlgebraic_algebraMap k)
  · intro hf
    have sum := (converges sol (embed α) hx.2).of_norm.hasSum
    obtain ⟨k,r⟩ := regularAt hf sum
    exact ⟨k,regularSum r sum⟩

/-- Corollary 2.3 for a polynomial right-hand side, at every point of the disc, with
A(3) from `I4R4Final.third` (Matveev only). Same proof as `scalarValue`, polynomial branch. -/
theorem scalarValuePolynomial (mat : I4Base.AllPrimeLogs) (hs : PrimeSet S)
    {P : MvPolynomial S K} (hp : P ≠ 0)
    (A : L → MvPolynomial S K) (z : PowerSeries.constantCoeff g = 0)
    (eq : applyOp S P g = expression S L A) (hx : InDisc α)
    (R : K[X]) (r : applyOp S P g = (R : Series)) :
    ((∃ k : K, germ g (embed α) = embed k) ↔ g ∈ rational) ∧
      (g ∈ rational ↔ ∀ j, P ∣ A j) ∧
      ((¬ ∀ j, P ∣ A j) → Transcendental K (germ g (embed α))) := by
  have sol : SolutionOn S g := ⟨hs,z,P,hp,eq.symm ▸ expressionAllowed hs A⟩
  have sp : Specializes (fun _ : Unit => g) α :=
    (I4R4Final.third mat S hs α hx Unit _ (fun _ => ⟨hs,z,P,hp,R,r⟩)).1
  have rat := scalarRational hs hp z eq
  refine ⟨⟨?_,?_⟩,rat,fun nd => transcendentalOfSpecializes sp (mt rat.mp nd)⟩
  · rintro ⟨k,hk⟩
    by_contra nr
    have tr := transcendentalOfSpecializes sp nr
    rw [hk] at tr
    exact tr (isAlgebraic_algebraMap k)
  · intro hf
    have sum := (converges sol (embed α) hx.2).of_norm.hasSum
    obtain ⟨k,r⟩ := regularAt hf sum
    exact ⟨k,regularSum r sum⟩

theorem eval₂_scale {σ R A : Type*} [CommSemiring R] [CommSemiring A] {P : MvPolynomial σ R}
    {d : ℕ} (h : P.IsHomogeneous d) (φ : R →+* A) (c : A) (v : σ → A) :
    eval₂ φ (fun j => c * v j) P = c ^ d * eval₂ φ v P := by
  conv_lhs => rw [P.as_sum]
  conv_rhs => rw [P.as_sum]
  rw [eval₂_sum, eval₂_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [eval₂_monomial, eval₂_monomial]
  simp only [Finsupp.prod, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rw [← h.degree_eq_sum_deg_support ha]
  ring

end I4Base.Run102
