import Core.Return184
import Core.Rational185
noncomputable section
namespace II185
open II105 PowerSeries

private theorem transfer {k E ι : Type} [Field k] [Field E] [Algebra k E] [Finite ι]
    (x y : ι → E) (h : AlgebraicIndependent k x)
    (hy : ∀ i, x i ∈ Algebra.adjoin k (Set.range y)) : AlgebraicIndependent k y := by
  let S := Algebra.adjoin k (Set.range y)
  let u : ι → S := fun i => ⟨x i,hy i⟩
  let v : ι → S := fun i => ⟨y i,Algebra.subset_adjoin ⟨i,rfl⟩⟩
  have hu : AlgebraicIndependent k u := AlgebraicIndependent.of_comp S.val h
  have top : Algebra.adjoin k (Set.range v) = ⊤ := by
    apply Subalgebra.map_injective (show Function.Injective S.val from Subtype.val_injective)
    rw [AlgHom.map_adjoin,← Set.range_comp,Algebra.map_top,S.range_val]
    rfl
  let : Algebra.IsAlgebraic (Algebra.adjoin k (Set.range v)) S :=
    ⟨fun a => isAlgebraic_algebraMap (A := S)
      (⟨a,by rw [top];trivial⟩ : Algebra.adjoin k (Set.range v))⟩
  have hv := Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite k v hu.cardinalMk_le_trdeg
  exact hv.1.map' (f:=S.val) (show Function.Injective S.val from Subtype.val_injective)

private theorem polyMem (P : Polynomial ℂ) : inc P.toPowerSeries ∈ base := by
  have hx : inc X ∈ base := IntermediateField.subset_adjoin ℂ _ (Set.mem_singleton _)
  induction P using Polynomial.induction_on' with
  | add p q hp hq => rw [Polynomial.coe_add,map_add]; exact base.add_mem hp hq
  | monomial i c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial,Polynomial.coe_mul,Polynomial.coe_pow,
      Polynomial.coe_X,Polynomial.coe_C,map_mul,map_pow]
    apply base.mul_mem _ (base.pow_mem hx i)
    rw [show (C c : PowerSeries ℂ) = algebraMap ℂ (PowerSeries ℂ) c from rfl]
    change algebraMap (PowerSeries ℂ) Fr _ ∈ base
    rw [← IsScalarTower.algebraMap_apply]
    exact base.algebraMap_mem c

private abbrev D : PowerSeries ℂ → PowerSeries ℂ := fun g => derivative g

private theorem bounded (f : PowerSeries ℂ) (N : ℕ) (n i : ℕ) (h : n+i < N)
    (P : Polynomial ℂ) :
    inc (theta^[n] (P.toPowerSeries * D^[i] f)) ∈
      Algebra.adjoin base (Set.range fun j : Fin N => inc (D^[j.val] f)) := by
  let S := Algebra.adjoin base (Set.range fun j : Fin N => inc (D^[j.val] f))
  induction n generalizing i P with
  | zero =>
    rw [Function.iterate_zero_apply,map_mul]
    exact S.mul_mem (S.algebraMap_mem (⟨_,polyMem P⟩ : base))
      (Algebra.subset_adjoin ⟨⟨i,by omega⟩,rfl⟩)
  | succ n ih =>
    rw [Function.iterate_succ_apply,theta_leibniz,II181.thetaPoly,II181.thetaAdd,map_add]
    apply S.add_mem (ih i (by omega) _)
    have he : P.toPowerSeries * theta (D^[i] f) =
        (P*Polynomial.X).toPowerSeries * D^[i+1] f := by
      rw [Polynomial.coe_mul,Polynomial.coe_X,Function.iterate_succ_apply',mul_assoc]
      rfl
    rw [he]
    exact ih (i+1) (by omega) _

theorem ordinary (f : PowerSeries ℂ)
    (h : AlgebraicIndependent base (fun j : ℕ => inc (theta^[j] f))) :
    AlgebraicIndependent base (fun j : ℕ => inc ((fun g : PowerSeries ℂ => derivative g)^[j] f)) := by
  have seg (N : ℕ) : AlgebraicIndependent base (fun j : Fin N => inc (D^[j.val] f)) := by
    refine transfer (k:=↥base) (fun i : Fin N => inc (theta^[i.val] f)) _ (h.comp (fun i : Fin N => i.val) Fin.val_injective) ?_
    intro i
    have hh := bounded f N i.val 0 (by omega) 1
    rw [Polynomial.coe_one,one_mul] at hh
    exact hh
  apply algebraicIndependent_of_finite_type
  intro t ht
  obtain ⟨n,hn⟩ := ht.bddAbove
  let e : t → Fin (n+1) := fun i => ⟨i.val,Nat.lt_succ_of_le (hn i.property)⟩
  have ei : Function.Injective e := fun _ _ he => Subtype.ext (congrArg Fin.val he)
  exact (seg (n+1)).comp e ei
end II185
