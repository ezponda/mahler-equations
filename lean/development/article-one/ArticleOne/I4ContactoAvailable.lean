import ArticleOne.I4ContactoCentres
open ArticleI Finset Real
open scoped Classical
namespace I4Contacto.Effective
noncomputable section
variable {I : Type} {S : Alphabet} {f : I → Series} {M M₀ H J d K : ℕ}

def density (K : ℕ) : ℝ := (1+2*(K:ℝ))⁻¹

theorem available (hs : PrimeSet S) (sol : ∀ i, SolutionOn S (f i))
    (a : ∀ i, Data S (f i)) (hm : M₀ ≤ M) (pm : 0 < M) (gh : M^2 < H) (hi : H ≤ 4^M)
    (E : List ℤ) (ran : ∀ j∈E,0≤j∧j≤H) (nd : E.Nodup)
    (count : H+1 ≤ (1+2*M^2*K)*E.length)
    (sep : let T := shifted E (multipleSet S H M J (support a)) d
           ∀ i ∈ T, ∀ j ∈ T, i < j → i+M^2 < j) : Available51 hs a d J M₀ (density K) H := by
  refine ⟨M,hm,gh,hi,E,ran,nd,?_,⟨fromSeparation hs sol a pm sep⟩⟩
  unfold density
  rw [inv_mul_le_iff₀ (by positivity)]
  have l : H ≤ (1+2*K)*(M^2*E.length) := by
    refine le_trans (Nat.le_succ H) (count.trans ?_)
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ (by nlinarith [show 1 ≤ M^2 by exact Nat.one_le_iff_ne_zero.mpr (by positivity)])
  exact_mod_cast l

theorem availableOfPacking (hs : PrimeSet S) (sol : ∀ i, SolutionOn S (f i))
    (a : ∀ i, Data S (f i)) (hm : M₀ ≤ M) (pm : 0 < M) (gh : M^2 < H) (hi : H ≤ 4^M)
    (A P : Finset ℤ) (pos : A.Nonempty) (size : P.card ≤ K*A.card)
    (incl : let T := sumsAtMost (multipleSet S H M J (support a)) d
            ∀ z ∈ A, ∀ t ∈ T, ∀ u ∈ T, z-t+u ∈ P)
    (gap : ∀ z ∈ A, ∀ p ∈ P, -((M^2:ℕ):ℤ) ≤ z-p → z-p ≤ (M^2:ℕ) → z=p) :
    Available51 hs a d J M₀ (density K) H := by
  obtain ⟨E,ran,nd,count,ind⟩ := centres (H:=H) A P pos size incl gap
  apply available hs sol a hm pm gh hi E ran nd count
  dsimp only
  rintro _ ⟨j,hj,t,ht,rfl⟩ _ ⟨k,hk,u,hu,rfl⟩ lt
  by_contra! h
  exact ind j hj k hk ⟨t,ht,u,hu,by omega,by omega,by omega⟩
