import ArticleOne.BEnlarge
noncomputable section
namespace I6B
open ArticleI ArticleI.Manuscript I4Base
open scoped Classical
variable {S : Alphabet} {M b D : ℕ} {I : Type} [Fintype I] {α : K}

theorem rank_ideal (a : I → Weight S M b D) (hs : Bases S) (hm : 0 < M) (hb : 0 < b)
    (ha : InDisc α) (y : I → ℂ) (v : Values (series a) α y) :
    RankAndIdeal (series a) α y := by
  obtain ⟨J,g,inj,span,li⟩ := exists_linearIndependent' K (cl ∘ series a)
  let _ : Fintype J := Fintype.ofInjective g inj
  have ai : AlgebraicIndependent K (y ∘ g) := by
    apply independent_values (a ∘ g) hs hm hb _ ha _ (fun j => v (g j))
    intro c p
    exact Fintype.linearIndependent_iff.mp li c ((class_zero (a ∘ g) hs hm hb c).mpr p)
  constructor
  · rw [fieldReduction v g span,independentDegree ai,classRank,← span,finrank_span_eq_card li]
  exact kernelViaSublist _ y g ai (killsGenerators v) (basisReduction v g span)

def periodic_affines (a : I → Weight S M b D) (α : K) : Set (MvPolynomial I K) :=
  {p | ∃ (c : I → K) (z : K),
    Periodic (fun n => ∑ i, c i * (a i).seq n) ∧
    HasSum (fun n => embed (∑ i, c i * (a i).seq n) * embed α ^ n) (embed z) ∧
    p = (∑ i, MvPolynomial.C (c i) * MvPolynomial.X i) - MvPolynomial.C z}

theorem affines_eq (a : I → Weight S M b D) (hs : Bases S) (hm : 0 < M) (hb : 0 < b)
    (y : I → ℂ) (v : Values (series a) α y) :
    generators (series a) α = periodic_affines a α := by
  have E (c : I → K) : term (∑ i, c i • series a i) (embed α) =
      fun n => embed (∑ i, c i * (a i).seq n) * embed α ^ n := by
    rw [← series_combination]
    funext n; simp [term]
  ext P
  constructor
  · rintro ⟨c,z,⟨N,Q,r,nz,eq⟩,rfl⟩
    refine ⟨c,z,(class_zero a hs hm hb c).mp ?_,?_,rfl⟩
    · simp only [← map_smul,← map_sum]
      exact (Submodule.Quotient.mk_eq_zero rational).mpr ⟨N,Q,r⟩
    have H := linearSum v c
    rw [← E,← regularSum ⟨N,Q,r,nz,eq⟩ H]
    exact H
  rintro ⟨c,z,p,s,h⟩
  have R := periodic_rational p
  rw [series_combination] at R
  rw [← E] at s
  obtain ⟨k,hk⟩ := regularAt R s
  have Z := embed.injective (regularSum hk s)
  subst k
  exact ⟨c,z,hk,h⟩

def valuesAt (a : I → Weight S M b D) (α : K) (i : I) := value (series a i) (embed α)

omit [Fintype I] in
theorem valuesAt_spec (a : I → Weight S M b D) (ha : InDisc α) :
    Values (series a) α (valuesAt a α) :=
  fun i => ((a i).converges _ ha.2).of_norm.hasSum

theorem theorem_B (a : I → Weight S M b D) (hs : Bases S) (hm : 0 < M) (hb : 0 < b)
    (ha : InDisc α) :
    (∀ i, Converges (series a i)) ∧
    Algebra.trdeg K (IntermediateField.adjoin K (Set.range (valuesAt a α))) =
      (rank a : Cardinal) ∧
    complexDegree (series a) = (rank a : Cardinal) ∧
    RingHom.ker (MvPolynomial.aeval (valuesAt a α) : MvPolynomial I K →ₐ[K] ℂ).toRingHom =
      Ideal.span (periodic_affines a α) := by
  have v := valuesAt_spec a ha
  obtain ⟨r,h⟩ := rank_ideal a hs hm hb ha _ v
  rw [class_rank a hs hm hb] at r
  rw [affines_eq a hs hm hb _ v] at h
  exact ⟨fun i => (a i).converges,r,functional_B a hs hm hb,h⟩
end I6B
