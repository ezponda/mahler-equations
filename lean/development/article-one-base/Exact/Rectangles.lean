import Exact.Sparse

/-! The quotient rank of every positive rectangle, with no arithmetic assumption. -/
noncomputable section
namespace ArticleI
open PowerSeries

def cell (f : Series) (i j : ℕ) := cl (V (2^i*3^j) f)
def grid (f : Series) (m n : ℕ) (u : Fin m × Fin n) :=
  V (2^u.1.val*3^u.2.val) f

theorem cellRelation {f : Series} (h : Pascal f) (i j : ℕ) :
    cell f i j = cell f (i+1) j + cell f i (j+1) := by
  let d := 2^i*3^j
  have hd : 0 < d := by unfold d; positivity
  have hz : cl (V d X) = 0 := by
    apply (Submodule.Quotient.mk_eq_zero rational).mpr
    exact ⟨Polynomial.X^d,1,by simp [Represents,VX hd.ne']⟩
  have e := congrArg cl (pascalTranslate h hd)
  rw [map_sub,map_sub,hz,sub_eq_zero,sub_eq_iff_eq_add',show d*2 = 2^(i+1)*3^j by
    unfold d; ring,show d*3 = 2^i*3^(j+1) by unfold d; ring] at e
  exact e

theorem gridSpan {f : Series} (h : Pascal f) {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    Submodule.span K (Set.range (cl ∘ grid f m n)) =
      Submodule.span K (Set.range (fun i : Fin (m+n-1) => cl (V (2^i.val) f))) := by
  let A := Submodule.span K (Set.range (cl ∘ grid f m n))
  let B := Submodule.span K (Set.range (fun i : Fin (m+n-1) => cl (V (2^i.val) f)))
  have left (i j : ℕ) (lt : i+j < m+n-1) : cell f i j ∈ B := by
    induction j generalizing i with
    | zero =>
      apply Submodule.subset_span
      exact ⟨⟨i,by omega⟩,by simp [cell]⟩
    | succ j ih =>
      rw [← sub_eq_iff_eq_add'.mpr (cellRelation h i j)]
      exact B.sub_mem (ih i (by omega)) (ih (i+1) (by omega))
  have right (i j : ℕ) (lt : i+j < m+n-1) (jl : j < n) : cell f i j ∈ A := by
    induction i generalizing j with
    | zero =>
      exact Submodule.subset_span ⟨(⟨0,hm⟩,⟨j,jl⟩),rfl⟩
    | succ i ih =>
      by_cases small : i+1 < m
      · exact Submodule.subset_span ⟨(⟨i+1,small⟩,⟨j,jl⟩),rfl⟩
      rw [← sub_eq_iff_eq_add.mpr (cellRelation h i j)]
      exact A.sub_mem (ih j (by omega) jl) (ih (j+1) (by omega) (by omega))
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨⟨i,j⟩,rfl⟩
    exact left i.val j.val (by omega)
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    change cl (V (2^i.val) f) ∈ A
    simpa only [cell,pow_zero,mul_one] using right i.val 0 (by omega) hn

theorem gridRank {f : Series} (h : Pascal f) {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    classRank (grid f m n) = m+n-1 := by
  rw [classRank,gridSpan h hm hn,finrank_span_eq_card (rowIndependent h _),Fintype.card_fin]

theorem pascalRectanglesOf (hind : ∀ α, InDisc α → IndependentAt pair α) :
    PascalRectangles := by
  intro f h α ha m n hm hn
  obtain ⟨_,y,v,e,_⟩ := specialize ha (hind α ha) _ (grid f m n)
    (fun _ => pascalSolution h (by positivity))
  rw [gridRank h hm hn] at e
  exact ⟨y,fun i j => (Vsum (by positivity)).mp (v (i,j)),e⟩

theorem twoThirds : InDisc (2/3) := by
  constructor
  · norm_num
  · rw [map_div₀,map_ofNat,map_ofNat,norm_div]
    norm_num

theorem pascalPairOf (hind : IndependentAt pair (2/3)) : PascalPair := by
  intro f h
  let g (i : Fin 2) := V (2^i.val) f
  have sol : ∀ i, SolutionOn pair (g i) := fun _ => pascalSolution h (by positivity)
  let y (i : Fin 2) := ∑' n, term (g i) (embed (2/3)) n
  have v : Values g (2/3) y := fun i => (converges (sol i) _ twoThirds.2).of_norm.hasSum
  refine ⟨y,?_,?_,hind _ g sol (rowIndependent h 2) y v⟩
  · have s := (Vsum (by decide : 0 < 2^(0:ℕ))).mp (v 0)
    norm_num at s
    exact s
  · have s := (Vsum (by decide : 0 < 2^(1:ℕ))).mp (v 1)
    rw [map_div₀,map_ofNat,map_ofNat,show ((2:ℂ)/3)^(2^(1:ℕ)) = 4/9 by norm_num] at s
    exact s

theorem reciprocalDisc {b : ℕ} (hb : 2 ≤ b) : InDisc (1/(b:K)) := by
  have h : (1:ℝ) < b := by exact_mod_cast (show 1 < b by omega)
  constructor
  · exact div_ne_zero one_ne_zero (Nat.cast_ne_zero.mpr (by omega))
  · rw [map_div₀,map_one,map_natCast,norm_div,norm_one,Complex.norm_natCast]
    exact (div_lt_one (by linarith)).mpr h

theorem theoremAOfIndependent
    (ht : ∀ p q : ℕ, p.Prime → q.Prime → p ≠ q → ∀ α, InDisc α → IndependentAt {p,q} α)
    (hr : ∀ S : Alphabet, PrimeSet S → ∀ b : ℕ, 2 ≤ b → IndependentAt S (1 / (b : K))) :
    TheoremA :=
  ⟨fun p q hp hq he α ha => specialize ha (ht p q hp hq he α ha),
   fun S hs b hb => specialize (reciprocalDisc hb) (hr S hs b hb)⟩
end ArticleI
