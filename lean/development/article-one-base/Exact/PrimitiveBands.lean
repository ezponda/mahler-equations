import Exact.FastWitness

/-! The recurrence on actual primitive coordinates, simultaneously for
all linear combinations. The bounds use the original finite supports. -/
noncomputable section
namespace ArticleI
open scoped Classical
variable {T : Alphabet} {L : Labels} {I : Type} [Fintype I]

structure PrimitiveBands (s : Axis T) (L : Labels) (f : I → Series) where
  ht : PrimeSet T
  hz : ∀ i, PowerSeries.constantCoeff (f i) = 0
  D : MvPolynomial T K
  sec : MvPolynomial.X s.x ∣ 1-D
  cone : s.cone D
  sl : extremePair s.x s.y D s.u s.v
  U : RowRing T
  inv : (D : RowRing T)*U = 1
  A : I → L → MvPolynomial T K
  least : ∀ B, (∀ i j, D ∣ B*A i j) → D ∣ B
  eq : ∀ i, applyOp T D (f i) = expression T L (A i)

namespace PrimitiveBands
variable {s : Axis T} {f : I → Series} (r : PrimitiveBands s L f)

def num (j : L) := Fintype.linearCombination K (fun i => r.A i j)
def frac (j : L) : (I → K) →ₗ[K] RowRing T where
  toFun c := (r.num j c : RowRing T)*r.U
  map_add' c d := by rw [map_add,MvPolynomial.coe_add,add_mul]
  map_smul' k c := by rw [map_smul,MvPolynomial.coe_smul,smul_mul_assoc];rfl

theorem formalEq (j : L) (c : I → K) :
    (r.D : RowRing T)*r.frac j c = (r.num j c : RowRing T) := by
  change (r.D : RowRing T)*((r.num j c : RowRing T)*r.U) = _
  rw [mul_left_comm,r.inv,mul_one]

def pool := Finset.univ.biUnion fun i => Finset.univ.biUnion fun j => (r.A i j).support
def cost := r.pool.sup fun a => a s.x + s.v*a s.y
def width := r.D.support.sup fun a => a s.x
def bottom : ℤ := -(r.cost : ℤ)

theorem inside (j : L) (c : I → K) : (r.num j c).support ⊆ r.pool := by
  intro a ha
  have n := MvPolynomial.mem_support_iff.mp ha
  rw [num,Fintype.linearCombination_apply,MvPolynomial.coeff_sum] at n
  obtain ⟨i,hi,z⟩ := Finset.exists_ne_zero_of_sum_ne_zero n
  rw [MvPolynomial.coeff_smul] at z
  exact Finset.mem_biUnion.mpr ⟨i,hi,Finset.mem_biUnion.mpr
    ⟨j,Finset.mem_univ _,MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul z)⟩⟩

theorem floorBound (a) (ha : a ∈ r.pool) : r.bottom ≤ (s.tag a).1 := by
  have h : a s.x + s.v*a s.y ≤ r.cost := Finset.le_sup (f:=fun a => a s.x + s.v*a s.y) ha
  simp only [bottom,Axis.tag]
  omega

theorem origin (j : L) (c : I → K) (a : T →₀ ℕ)
    (nz : MvPowerSeries.coeff a (r.frac j c) ≠ 0) :
    r.bottom ≤ (s.tag a).1 ∧ ∃ b ∈ r.pool, (s.tag b).2 = (s.tag a).2 := by
  obtain ⟨b,hb,le,e⟩ := s.ancestor r.sec r.cone (r.formalEq j c) a nz
  have m := r.inside j c hb
  exact ⟨(r.floorBound b m).trans le,b,m,e⟩

def row (j : L) (e : s.Outside → ℤ) (w : ℕ) :=
  (s.band (r.bottom+w,e)).comp (r.frac j)

def recurrence (j : L) (e : s.Outside → ℤ) : WeightRecurrence (r.row j e) where
  D := s.face r.D
  N := fun w c => s.slice (r.bottom+w,e) (r.num j c)
  L := r.width
  C := r.cost
  nz := s.faceConstant _ r.sec
  degD := fun _ => s.sliceBound _ _ (fun a ha => Finset.le_sup (f:=fun a => a s.x) ha)
  degN := fun _ c => s.sliceBound _ _ (fun a ha => (Nat.le_add_right _ _).trans
    (Finset.le_sup (f:=fun a => a s.x + s.v*a s.y) (r.inside j c ha)))
  eq := by
    intro w c
    have low := s.below r.sec r.cone (r.formalEq j c) (fun a ha => r.floorBound a (r.inside j c ha))
    have z := s.weightConvolution _ r.cone _ _ e low w
    rw [r.formalEq,Finset.sum_range_succ,Nat.sub_self] at z
    simp only [row,LinearMap.comp_apply,s.sliceImage,z,add_sub_cancel_left]

def slow : Submodule K (I → K) := ⨅ j : L, ⨅ t : s.Tag,
  polynomialBands.comap ((s.band t).comp (r.frac j))

theorem slowIff (c : I → K) :
    c ∈ r.slow ↔ ∀ j t, s.band t (r.frac j c) ∈ polynomialBands := by
  simp [slow,Submodule.mem_iInf]

theorem proper : r.slow ≠ ⊤ := by
  obtain ⟨i,j,t,nz⟩ := s.fastWitness r.sec r.cone r.sl r.inv r.least
  intro eq
  have v := (r.slowIff (Pi.single i 1)).mp (by rw [eq];trivial) j t
  apply nz
  have e : r.num j (Pi.single i 1) = r.A i j := by
    simp [num,Fintype.linearCombination_apply,Pi.single_apply,ite_smul]
  change s.band t ((r.num j (Pi.single i 1) : RowRing T)*r.U) ∈ polynomialBands at v
  rwa [e] at v
end PrimitiveBands
end ArticleI
