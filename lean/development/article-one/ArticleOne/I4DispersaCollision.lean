import ArticleOne.I4BaseExclude
import ArticleOne.I4DispersaGap
import ArticleOne.I4ContactoIntegralBasis
import ArticleOne.I4DispersaSame
import ArticleOne.I4DispersaSeries
noncomputable section
namespace I4Dispersa
open Finset
open NumberField Real MvPolynomial
open scoped Classical NumberField
namespace Boxes
variable {K : Type} [Field K] [NumberField K] {R d : ℕ}

open I4Base.Reduction
variable {H m D : ℕ} [NeZero m] {α : K} {C : ℝ}

structure Costs (K : Type) [Field K] [NumberField K] where
  B : ℝ
  Z : ℝ
  bp : 0 ≤ B
  zp : 0 ≤ Z
  basis : ∀ (c : I4Contacto.IB K → ℤ) (T : ℝ),
      (∀ i, |(c i:ℝ)| ≤ exp T) → IntegralHouse (lin K c) (T+B)
  out : ∀ {R d : ℕ} (P : MvPolynomial (Fin R) K) (L : ℝ),
      P.totalDegree ≤ d → PolyHouse P L →
      P ∈ lattice K R d (-⌊Z*exp L⌋) ⌊Z*exp L⌋

theorem costs (K : Type) [Field K] [NumberField K] : Nonempty (Costs K) := by
  obtain ⟨B,p,b⟩ := basisCost K
  obtain ⟨Z,q,z⟩ := outputGrid K
  exact ⟨⟨B,Z,p,q,b,z⟩⟩

def Exact (r : Fin R → ZMod m) (H d v D : ℕ) (α : K) (X Y : ℝ)
    (W : MvPolynomial (Fin R) K) :=
  ∃ (x : Idx R d H m → ℤ) (V : MvPolynomial (Fin R) K),
    x ≠ 0 ∧ (∀ i, |(x i:ℝ)| ≤ exp X) ∧ V.totalDegree ≤ d-v ∧ PolyHouse V Y ∧
    evalP r D α x = W*V

theorem collide (k : Costs K) (r : Fin R → ZMod m)
    (dp : 0 < D) (dc : (D:ℝ) ≤ C) (al : Sized ((D:K)*α) C)
    {A ε h C₂ E : ℝ} {u v : ℕ} (a : 0 < A) (ep : 0 < ε) (cp : 0 ≤ C₂)
    (g : 4*dim K*(C₂+1)/ε < A) (hh : h ≤ H/A) (vu : v ≤ u) (mh : m ≤ H)
    (dd : d = degree A u R) (vd : v ≤ d) (pe : 0 ≤ E)
    (smallP : H*log C+ε*m+log ((M R d:ℝ)*(H/m:ℕ)+1) ≤ C₂*H)
    (smallV : E+k.B+log ((M R d:ℝ)+1)+log 2+log (2*k.Z+1) ≤ H/A)
    (W : MvPolynomial (Fin R) K) (nz : W ≠ 0) (de : W.totalDegree = v)
    (wh : PolyHouse W (h+E)) :
    Exact r H d v D α (ε*m) (C₂*H-h+k.B+log 2) W := by
  let L := C₂*H+E+k.B+log ((M R d:ℝ)+1)+log 2
  have pm : 0 ≤ log ((M R d:ℝ)+1) := log_nonneg (by simp)
  have pl : 0 ≤ L := by
    unfold L
    linarith [k.bp,mul_nonneg cp (Nat.cast_nonneg H),log_nonneg (show (1:ℝ) ≤ 2 by norm_num)]
  have pz := k.zp
  have bd : 2*(k.Z*exp L)+1 ≤ exp (C₂*H+H/A) := by
    apply le_trans _ (exp_le_exp.mpr (show L+log (2*k.Z+1) ≤ C₂*H+H/A by unfold L; linarith))
    rw [Real.exp_add L (log (2*k.Z+1)),Real.exp_log (by positivity)]
    linarith [Real.one_le_exp_iff.mpr pl]
  have sz := size K R d H m v (ε*m) (C₂*H-h) _ _ (by positivity : 0 ≤ k.Z*exp L) bd
    (by rw [dd]; exact gap a ep cp g hh vu mh R)
  have vin {V : MvPolynomial (Fin R) K} (hv : V ∈ lattice K R (d-v) 0 ⌊exp (C₂*H-h)⌋) :=
    latticeHouse k.basis hv
  obtain ⟨x,hx,y,hy,ne,eq⟩ := identity _ _ (evalP r D α) W nz sz (by
    rintro ⟨x,V⟩ hx
    obtain ⟨px,pv⟩ := mem_product.mp hx
    obtain ⟨dx,bx⟩ := evalHouse r dp dc al px
    obtain ⟨dv,bv⟩ := vin pv
    apply k.out _ L
    · exact (totalDegree_sub _ _).trans (max_le dx ((totalDegree_mul _ _).trans (by omega)))
    · have hprod := productHouse wh bv (dv.trans (Nat.sub_le _ _))
      intro t
      apply (minus bx hprod t).mono
      unfold L
      rw [add_le_add_iff_right]
      exact max_le (by linarith [k.bp]) (by linarith))
  obtain ⟨px,vx⟩ := mem_product.mp hx
  obtain ⟨py,vy⟩ := mem_product.mp hy
  obtain ⟨dx,bx⟩ := vin vx
  obtain ⟨dy,by'⟩ := vin vy
  refine ⟨_,_,ne,?_,(totalDegree_sub _ _).trans (max_le dx dy),?_,eq⟩
  · intro i
    obtain ⟨l,b⟩ := memCube.mp px i
    obtain ⟨l',b'⟩ := memCube.mp py i
    rw [Pi.sub_apply,Int.cast_sub,abs_le]
    constructor <;> linarith [Int.le_floor.mp b,Int.le_floor.mp b',
      (show (0:ℝ) ≤ x.1 i by exact_mod_cast l),(show (0:ℝ) ≤ y.1 i by exact_mod_cast l')]
  · simpa using minus bx by'
end Boxes
end I4Dispersa
