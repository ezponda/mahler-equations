import CandidateI.InfinitePrimes.Rank
import CandidateI.InfinitePrimes.Transfer
import CandidateI.InfinitePrimes.Lambert
import CandidateI.Principal

/-! The finite inputs. The operator rank identity is specialized only at places
where the article proves it, with the place outside the quantifier over lists. -/
set_option autoImplicit false
noncomputable section
namespace CandidateI.InfinitePrimes
open _root_.ArticleI _root_.ArticleI.Manuscript I4Base I4Base.Valuation I4Contacto I4Descenso
open CandidateI.Opening CandidateI.Values
open CandidateI.Principal
open scoped Classical

variable {α : K} {n : ℕ}

private theorem finite_data {b : Bool} {A : Fin n → Finset ℕ}
    (h : Valid (fun _ => b) (fun i => (A i : Set ℕ))) :
    (∀ i, PrimeSet (A i)) ∧ (∀ i, (A i).Nonempty) ∧ Function.Injective A := by
  refine ⟨fun i => (h.1 i).2,fun i => (h.1 i).1,fun i j e => h.2 ?_⟩
  simp only [e]

variable {E : Type} [Field E] [NumberField E] (v : Place E) (φ : K →+* evaluationField v)

/-- Theorem A(3) through the ordered-factorization corollary. -/
theorem finite_G_place [ExternalInput.Logarithms] (nz : α ≠ 0) (lt : ‖φ α‖ < 1) :
    FiniteCase φ (φ α) (fun _ : Fin n => false) := by
  unfold FiniteCase
  intro _ A h
  obtain ⟨prime,ne,inj⟩ := finite_data h
  obtain ⟨y,hy,ind⟩ := ordered_independent A prime ne inj nz v φ lt
  have eq : (fun i => value (φ α) false (A i)) = y := by
    funext i
    exact value_eq (φ := φ) (by rw [finite_G (prime i)]; exact hy i)
  rw [eq]
  exact ind

/-- Corollary 15.4 with the classes used in 1.2. The common degree is an upper bound. -/
theorem finite_T_place (nz : α ≠ 0) (lt : ‖φ α‖ < 1) :
    FiniteCase φ (φ α) (fun _ : Fin n => true) := by
  unfold FiniteCase
  intro _ A h
  obtain ⟨prime,ne,inj⟩ := finite_data h
  let U := Finset.univ.biUnion A
  have sub (i) : A i ⊆ U := Finset.subset_biUnion_of_mem A (Finset.mem_univ i)
  have hs : PrimeSet U := by
    intro p hp
    obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hp
    exact prime i p hi
  obtain ⟨W,eq,li⟩ := weights_for hs A sub ne inj
  let D := Finset.univ.sup (fun i => (W i).totalDegree)
  let a : Fin n → I6B.Weight U 1 1 D := fun i =>
    ⟨by decide,by decide,fun _ _ => W i,fun _ _ =>
      Finset.le_sup (f := fun i => (W i).totalDegree) (Finset.mem_univ i)⟩
  have same : I6B.series a = Valuation.valuationSeries ∘ W :=
    funext fun i => I6B.plain_series hs (W i)
  obtain ⟨y,hy,rank,_⟩ := corollary_15_4 (I6B.prime_bases hs)
    (fun _ => 1) (fun _ => 1) (fun _ => D) a α nz E v φ lt
  have ident : (fun i => value (φ α) true (A i)) = y := by
    funext i
    apply value_eq (φ := φ)
    rw [eq i,← I6B.plain_series hs]
    exact hy i
  rw [ident]
  apply independent_of_trdeg
  change _ = (I6B.rank a : Cardinal) at rank
  rw [rank,← I6B.class_rank a (I6B.prime_bases hs) (by decide) (by decide),same,
    _root_.ArticleI.classRank,finrank_span_eq_card li]

/-- Corollary 1.2 in its printed form, in the chosen complex embedding. -/
theorem finite_T_complex (nz : α ≠ 0) (lt : ‖embed α‖ < 1) :
    FiniteCase embed (embed α) (fun _ : Fin n => true) := by
  unfold FiniteCase
  intro _ A h
  obtain ⟨prime,ne,inj⟩ := finite_data h
  let f : Fin n → {S : Finset ℕ // S.Nonempty ∧ ∀ p ∈ S, p.Prime} :=
    fun i => ⟨A i,ne i,prime i⟩
  have fi : Function.Injective f := fun _ _ e => inj (congrArg Subtype.val e)
  have ind := (corollary_1_2 α nz lt).2.comp f fi
  have eq (i) : value (embed α) true (A i) =
      ∑' d : ℕ, if d ∈ Nat.factoredNumbers (A i) then
        embed α ^ d / (1 - embed α ^ d) else 0 := by
    simpa only [smooth_finite] using (hasSum_lambert (A i) lt).tsum_eq.symm
  simp_rw [eq]
  exact ind

section Mixed
variable {F : Type} [NormedField F]

/-- The rank part of 2.1 for all lists at one fixed image. -/
def RankAt (ψ : K →+* F) (z : F) : Prop :=
  let _ := ψ.toAlgebra
  ∀ (U : Alphabet) (hs : PrimeSet U) (L : Labels) (I : Type) [Fintype I]
    (B : I → L → RowRing U), (∀ i j, RegularOperator U (B i j)) →
    ∃ y : I → F, (∀ i, Absolute ψ z (Operators.action hs (B i)) (y i)) ∧
      Algebra.trdeg K (IntermediateField.adjoin K (Set.range y)) =
        (Operators.classRank B : Cardinal)

theorem finite_joint {ψ : K →+* F} {z : F} (rank : RankAt ψ z) (b : Fin n → Bool) :
    FiniteCase ψ z b := by
  unfold FiniteCase
  intro _ A h
  let _ : Algebra K F := ψ.toAlgebra
  let J := (Finset.univ.image A : Finset (Finset ℕ))
  let D : J → Finset ℕ := Subtype.val
  have good (j : J) : PrimeIndex (D j) := by
    obtain ⟨i,_,e⟩ := Finset.mem_image.mp j.property
    unfold D
    rw [← e]
    exact h.1 i
  let U := Finset.univ.biUnion D
  have hs : PrimeSet U := by
    intro p hp
    obtain ⟨j,_,hj⟩ := Finset.mem_biUnion.mp hp
    exact (good j).2 _ hj
  obtain ⟨B,reg,eq,full⟩ := full_rank hs D
    (fun j => Finset.subset_biUnion_of_mem D (Finset.mem_univ j))
    (fun j => (good j).1) Subtype.val_injective
  obtain ⟨y,hy,dim⟩ := rank U hs labels (Bool × ↥J) B reg
  have ai := independent_of_trdeg (k := K) y (by rw [dim,full])
  let f : Fin n → Bool × ↥J := fun i => (b i,⟨A i,Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩⟩)
  have fi : Function.Injective f := by
    intro i j e
    apply h.2
    exact congrArg (fun x : Bool × ↥J => (x.1,(x.2.val : Set ℕ))) e
  have ident : (fun i => value z (b i) (A i)) = y ∘ f := by
    funext i
    apply value_eq (φ := ψ)
    change Absolute ψ z (series (f i).1 (D (f i).2)) (y (f i))
    rw [eq]
    exact hy _
  rw [ident]
  exact ai.comp f fi

end Mixed
end CandidateI.InfinitePrimes
