import ArticleOne.BAnalytic
noncomputable section
namespace I6B
open ArticleI I4Base
open scoped Classical
variable {S : Alphabet} {M b D : ℕ} {I : Type} [Fintype I]

def periods : Submodule K (ℕ → K) where
  carrier := {u | Periodic u}
  zero_mem' := ⟨1,by decide,fun _ _ _ _ _ => rfl⟩
  add_mem' := by
    rintro u v ⟨T,ht,t⟩ ⟨U,hu,w⟩
    refine ⟨T*U,Nat.mul_pos ht hu,?_⟩
    intro n m hn hm q
    change n ≡ m [MOD T*U] at q
    exact congrArg₂ (· + ·) (t n m hn hm (q.of_dvd (dvd_mul_right _ _)))
      (w n m hn hm (q.of_dvd (dvd_mul_left _ _)))
  smul_mem' := by
    rintro c u ⟨T,ht,t⟩
    exact ⟨T,ht,fun n m p q e => congrArg (c • ·) (t n m p q e)⟩

def rank (a : I → Weight S M b D) :=
  Module.finrank K (Submodule.span K (Set.range fun i => periods.mkQ (a i).seq))

theorem class_rank (a : I → Weight S M b D) (hs : Bases S) (hm : 0 < M) (hb : 0 < b) :
    classRank (series a) = rank a := by
  let G := Fintype.linearCombination K (cl ∘ series a)
  let H := Fintype.linearCombination K (fun i => periods.mkQ (a i).seq)
  have E : G.ker = H.ker := by
    ext c
    have eq : H c = periods.mkQ (fun n => ∑ i, c i * (a i).seq n) := by
      have u : (fun n => ∑ i, c i * (a i).seq n) = ∑ i, c i • (a i).seq := by
        funext n
        simp
      rw [u,map_sum]
      simp only [H,Fintype.linearCombination_apply,map_smul]
    rw [LinearMap.mem_ker,LinearMap.mem_ker,eq,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
    change G c = 0 ↔ Periodic (fun n => ∑ i, c i * (a i).seq n)
    simpa only [G,Fintype.linearCombination_apply,Function.comp_apply] using class_zero a hs hm hb c
  have g := G.finrank_range_add_finrank_ker
  have h := H.finrank_range_add_finrank_ker
  rw [E] at g
  unfold classRank rank
  rw [← Fintype.range_linearCombination,← Fintype.range_linearCombination]
  exact Nat.add_right_cancel (g.trans h.symm)

def complexDegree (f : I → Series) :=
  letI : Algebra (Functional.Rat ℂ) (LaurentSeries ℂ) := CoeffExtension.rationalLaurent.toAlgebra
  Algebra.trdeg (Functional.Rat ℂ) (IntermediateField.adjoin (Functional.Rat ℂ)
    (Set.range (Functional.formalMap (K := K) (L := ℂ) ∘ f)))

theorem functional_B (a : I → Weight S M b D) (hs : Bases S) (hm : 0 < M) (hb : 0 < b) :
    complexDegree (series a) = (rank a : Cardinal) := by
  obtain ⟨J,inst,B,_,all⟩ := functional a hs hm hb
  rw [← class_rank a hs hm hb]
  exact (all ℂ).1
end I6B
