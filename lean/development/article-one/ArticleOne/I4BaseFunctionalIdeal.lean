import ArticleOne.I4BaseDiscBasis
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.AlgebraicIndependent.Basic

noncomputable section
namespace I4Base.Functional
open MvPolynomial
open scoped Classical
variable {k L E I J : Type} [Field k] [Field L] [Field E]
    [Algebra k L] [Algebra L E] [Fintype I] [Fintype J]

def forms (M : I → J → k) (b : I → L) : Set (MvPolynomial I L) :=
  {P | ∃ c : I → k, (∀ j, ∑ i, c i * M i j = 0) ∧
    P = ∑ i, C (algebraMap k L (c i)) * (X i - C (b i))}

private theorem residual {V : Type} [AddCommGroup V] [Module k V] (a : J → I) (m : J → k)
    (i : I) (x : I → V) :
    (∑ l, ((if i = l then 1 else 0) - ∑ j, if a j = l then m j else 0) • x l) =
      x i - ∑ j, m j • x (a j) := by
  classical
  simp only [sub_smul,Finset.sum_smul,Finset.sum_sub_distrib,ite_smul,one_smul,zero_smul]
  rw [Finset.sum_comm (s := Finset.univ (α := I)) (t := Finset.univ (α := J))]
  simp

/-- All relations come from affine forms with a row in the kernel over the constant field. -/
theorem ideal (a : J → I) (M : I → J → k) (b : I → L)
    (rows : ∀ j l, M (a j) l = if j = l then 1 else 0)
    (g : J → E) (ind : AlgebraicIndependent L g) (f : I → E)
    (affine : ∀ i, f i = algebraMap L E (b i) +
      ∑ j, algebraMap L E (algebraMap k L (M i j)) * g j) :
    RingHom.ker (aeval f).toRingHom = Ideal.span (forms M b) := by
  let A := Ideal.span (forms M b)
  have kill : A ≤ RingHom.ker (aeval f).toRingHom := by
    apply Ideal.span_le.mpr
    rintro P ⟨c,hc,rfl⟩
    apply RingHom.mem_ker.mpr
    change aeval f _ = 0
    simp only [map_sum,map_mul,map_sub,aeval_C,aeval_X,affine,add_sub_cancel_left]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ => ?_
    simp only [← mul_assoc,← map_mul,← Finset.sum_mul,← map_sum,hc,map_zero,zero_mul]
  let q : I → MvPolynomial J L := fun i =>
    C (b i) + ∑ j, C (algebraMap k L (M i j)) * X j
  have aq : (aeval g).comp (aeval q) = aeval f := by
    ext i
    simp [q,affine]
  have aq0 {P : MvPolynomial I L} (hp : P ∈ RingHom.ker (aeval f).toRingHom) :
      aeval q P = 0 := by
    apply (algebraicIndependent_iff_injective_aeval.mp ind)
    rw [map_zero,← AlgHom.comp_apply,aq]
    exact hp
  let u := Ideal.Quotient.mkₐ L A
  let v : J → MvPolynomial I L ⧸ A := fun j => u (X (a j) - C (b (a j)))
  have factor : u = (aeval v).comp (aeval q) := by
    ext i
    let c : I → k := fun l =>
      (if i = l then 1 else 0) - ∑ j, if a j = l then M i j else 0
    have hc (l : J) : ∑ t, c t * M t l = 0 := by
      simpa only [c,smul_eq_mul,rows,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,
        ite_true,sub_self] using residual a (M i) i (fun t => M t l)
    have hgen : (∑ t, C (algebraMap k L (c t)) * (X t - C (b t))) ∈ A :=
      Ideal.subset_span ⟨c,hc,rfl⟩
    have he := residual a (M i) i (fun t => (X t : MvPolynomial I L) - C (b t))
    have sm (d : k) (p : MvPolynomial I L) : d • p = C (algebraMap k L d) * p := by
      rw [Algebra.smul_def, IsScalarTower.algebraMap_apply k L, algebraMap_eq]
    rw [show (∑ t, C (algebraMap k L (c t)) * (X t - C (b t))) = _ from
      (Finset.sum_congr rfl fun t _ => (sm (c t) _).symm).trans he] at hgen
    have h := Ideal.Quotient.eq_zero_iff_mem.mpr hgen
    change u ((X i - C (b i)) - ∑ j, M i j • (X (a j) - C (b (a j)))) = 0 at h
    have hC (c : L) : u (C c) = algebraMap L (MvPolynomial I L ⧸ A) c := u.commutes c
    simp only [map_sub,map_sum,sub_eq_zero,sm,map_mul,hC] at h
    simp only [AlgHom.comp_apply,aeval_X,q,map_add,map_sum,map_mul,aeval_C,v,map_sub,hC]
    rw [← h]
    abel
  refine le_antisymm (fun P hp => ?_) kill
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change u P = 0
  rw [factor,AlgHom.comp_apply,aq0 hp,map_zero]
end I4Base.Functional

namespace I4Base.Functional
open MvPolynomial
open scoped Classical
variable {k L E I J : Type} [Field k] [Field L] [Field E]
    [Algebra k L] [Algebra L E] [Fintype I] [Fintype J]

theorem classKernel (e : k →+* ℂ) {R : Submodule k (PowerSeries k)}
    {f : I → PowerSeries k} (B : Disc.Presentation e R f J) (c : I → k) :
    (∑ i, c i • f i) ∈ R ↔ ∀ j, ∑ i, c i * B.M i j = 0 := by
  have h : R.mkQ (∑ i, c i • f i) =
      ∑ j, (∑ i, c i * B.M i j) • R.mkQ (f (B.a j)) := by
    simp only [map_sum,map_smul]
    calc
      _ = ∑ i, c i • ∑ j, B.M i j • R.mkQ (f (B.a j)) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [B.coordinates]
      _ = _ := by
        simp_rw [Finset.smul_sum,Finset.sum_smul,mul_smul]
        rw [Finset.sum_comm]
  constructor
  · intro hm
    have hz : R.mkQ (∑ i, c i • f i) = 0 := (Submodule.Quotient.mk_eq_zero R).mpr hm
    rw [h] at hz
    exact Fintype.linearIndependent_iff.mp B.independent _ hz
  · intro hz
    apply (Submodule.Quotient.mk_eq_zero R).mp
    change R.mkQ (∑ i, c i • f i) = 0
    simp [h,hz]

theorem presentationIdeal (e : k →+* ℂ) {R : Submodule k (PowerSeries k)}
    {f : I → PowerSeries k} (B : Disc.Presentation e R f J)
    (ρ : Disc.Regular e →ₐ[k] L) (σ : PowerSeries k →+* E)
    (const : ∀ c : k, σ (algebraMap k (PowerSeries k) c) = algebraMap L E (algebraMap k L c))
    (remainder : ∀ r, σ (Disc.series e r) = algebraMap L E (ρ r))
    (ind : AlgebraicIndependent L (fun j => σ (f (B.a j)))) :
    RingHom.ker (aeval (σ ∘ f)).toRingHom = Ideal.span (forms B.M (ρ ∘ B.r)) := by
  apply ideal B.a B.M (ρ ∘ B.r) B.rows (fun j => σ (f (B.a j))) ind
  intro i
  simp only [Function.comp_apply]
  rw [B.formal i,map_add,map_sum,remainder,add_comm]
  simp only [map_mul,const]
end I4Base.Functional
