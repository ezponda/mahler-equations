import ArticleOne.I4ContactoAngleDissectArea
open Real MeasureTheory Set
open scoped ENNReal
namespace I4Contacto.Angles

/-- Uniform power-cost bound before iterating the dissection in each negative piece. -/
theorem dissectLower {ι κ : Type} [Countable ι] [Countable κ] {P : ι → Triangle}
    {N : κ → Triangle} {R g : ℝ} (pR : 0 < R) (pg : 0 < g) (hg : g < 1)
    (entropy : (2:ℝ)^(2-g)=3) (ds : Dissection P N R)
    (sp : Summable fun i => (P i).leg^(2-g)) (sn : Summable fun j => (N j).leg^(2-g)) :
    R^(2-g) ≤ (2+2*g/(1-g))*(∑' j, (N j).leg^(2-g)) := by
  have pData (i) := positiveIn (ds.pl i) (ds.pSub i)
  have pCap (i) : 2*(P i).leg ≤ R := by linarith [(pData i).1,(pData i).2,abs_nonneg (P i).v]
  have nCap (j) := negativeIn (ds.nl j) (ds.nSub j)
  have sep : Pairwise fun i j => Separate (P i) (P j) := by
    intro i j ne w v x y
    have e : (w,v) ∈ posSet (P i) := x
    exact Set.disjoint_left.mp (ds.positiveDisjoint ne) e y
  have le := integratedStrips P N pg hg pR entropy ds.pl ds.nl pCap nCap sp sn
    (fun t pt => stripsBound P N (fun i => (ds.pl i).le) (fun j => (ds.nl j).le) pt
      (fun i => (pData i).1) (fun i => (pData i).2) sep ds.cross ds.cover)
  have sP := squareSummable (fun i => (P i).leg) pg pR ds.pl (fun i => by linarith [pCap i]) sp
  have sN := squareSummable (fun j => (N j).leg) pg pR ds.nl nCap sn
  have balance := areaBalance pR.le ds sP sN
  have nle : R^(-g)*(∑' j, (N j).leg^2) ≤ ∑' j, (N j).leg^(2-g) := by
    rw [← sN.tsum_mul_left]
    apply Summable.tsum_le_tsum _ (sN.mul_left _) sn
    intro j
    have b := rpow_le_rpow_of_nonpos (ds.nl j) (nCap j) (by linarith : -g ≤ 0)
    calc
      _ ≤ (N j).leg^(-g)*(N j).leg^2 := mul_le_mul_of_nonneg_right b (sq_nonneg _)
      _ = _ := by rw [← rpow_two,← rpow_add (ds.nl j),show -g+2=2-g by ring]
  have pl : R^(-g)*(∑' i, (P i).leg^2) ≤ (2*g/(1-g)+1)*(∑' j, (N j).leg^(2-g)) := by
    have h := mul_le_mul_of_nonneg_left le pg.le
    have ng : g ≠ 0 := pg.ne'
    convert h using 1 <;> field_simp <;> ring
  calc
    R^(2-g) = R^(-g)*R^2 := by rw [← rpow_two,← rpow_add pR,show -g+2=2-g by ring]
    _ ≤ _ := by rw [balance,mul_add]; nlinarith only [pl,nle]
