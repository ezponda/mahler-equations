import Core.Build
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
noncomputable section
namespace II108
open II105 II106 II107 PowerSeries
variable {K E : Type} [Field K] [CharZero K] [Field E] [CharZero E]
    {l q : ℕ} [Fact l.Prime] {I : Type} {G : I → Type} (t : Data l q I G)
    (ι : E →+* K)
def up := PowerSeries.map (PowerSeries.map (PowerSeries.map ι))
theorem upP (p : Polynomial ℚ) : (liftP E p).map ι = liftP K p := by
  ext n
  simp [liftP]
theorem coeMap (p : Polynomial E) :
    PowerSeries.map ι p.toPowerSeries = (p.map ι).toPowerSeries := by
  ext n
  simp [Polynomial.coeff_coe]
theorem upConst (p : Polynomial ℚ) : up ι (constP E p) = constP K p := by
  simp [up,constP,coeMap,upP]
theorem upWeight (i : I) (x : E × E) (d : ℕ) :
    (weight t i x d).map ι = weight t i (ι x.1,ι x.2) d := by
  unfold weight
  split_ifs <;> simp [upP]
theorem upBranch (i : I) (x : E × E) (d : ℕ) :
    up ι (branch t i x d) = branch t i (ι x.1,ι x.2) d := by
  simp only [branch,map_add]
  congr 1
  · simp [up,coeMap,upWeight]
  · split_ifs <;> simp [up,constP,coeMap,upP]
theorem upSub (d : ℕ) (f : Germ E) :
    up ι (II106.subst d f) = II106.subst d (up ι f) := by
  unfold II106.subst
  split
  · ext s r
    simp [up,expandParameters,coeff_map,map_expand]
  · simp
theorem upSolution (i : I) (x : E × E) (g : G i) (f : Germ E)
    (h : solves t i x g f) : solves t i (ι x.1,ι x.2) g (up ι f) := by
  constructor
  · intro r s
    have e := h.1 r s
    unfold hassePair at *
    simp [up,coeff_map,e]
  · have e := congrArg (up ι) h.2
    simpa only [map_mul,map_sub,map_sum,upBranch,upConst,upSub] using e

theorem upJet (j r s : ℕ) (f : Germ E) :
    PowerSeries.map ι (theta^[j] (hassePair r s f)) =
      theta^[j] (hassePair r s (up ι f)) := by
  ext n
  simp [up,hassePair,coeff_map,coeff_theta_iterate]
