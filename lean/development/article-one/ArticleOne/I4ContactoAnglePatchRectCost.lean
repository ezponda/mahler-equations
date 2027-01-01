import ArticleOne.I4ContactoAnglePatchCuts
open Real MeasureTheory Set
open scoped ENNReal
namespace I4Contacto.Angles
noncomputable section

def translateTriangle (x y : ℝ) (T : Triangle) : Triangle :=
  ⟨T.c+x+y,T.v+x-y,T.leg⟩

def translatePoint (x y : ℝ) (z : ℝ × ℝ) : ℝ × ℝ := ((x+y)+z.1,(x-y)+z.2)

lemma translatedPos (x y : ℝ) (T : Triangle) (z : ℝ × ℝ) :
    z ∈ posSet (translateTriangle (-x) (-y) T) ↔ translatePoint x y z ∈ posSet T := by
  change T.c+-x+-y < z.1 ∧ |z.2-(T.v+-x- -y)| < T.leg-(z.1-(T.c+-x+-y)) ↔
    T.c < x+y+z.1 ∧ |x-y+z.2-T.v| < T.leg-(x+y+z.1-T.c)
  rw [show z.2-(T.v+-x- -y)=x-y+z.2-T.v by ring]
  constructor <;> rintro ⟨a,b⟩ <;> exact ⟨by linarith,by linarith⟩

lemma translatedNeg (x y : ℝ) (T : Triangle) (z : ℝ × ℝ) :
    z ∈ negSet (translateTriangle (-x) (-y) T) ↔ translatePoint x y z ∈ negSet T := by
  change z.1 < T.c+-x+-y ∧ |z.2-(T.v+-x- -y)| < T.leg-(T.c+-x+-y-z.1) ↔
    x+y+z.1 < T.c ∧ |x-y+z.2-T.v| < T.leg-(T.c-(x+y+z.1))
  rw [show z.2-(T.v+-x- -y)=x-y+z.2-T.v by ring]
  constructor <;> rintro ⟨a,b⟩ <;> exact ⟨by linarith,by linarith⟩

lemma translatedRect (x y W D : ℝ) (z : ℝ × ℝ) :
    z ∈ rectWV 0 0 W D ↔ translatePoint x y z ∈ rectWV x y W D := by
  change _ ↔ (x ≤ (x+y+z.1+(x-y+z.2))/2 ∧ (x+y+z.1+(x-y+z.2))/2 ≤ x+W) ∧
    (y ≤ (x+y+z.1-(x-y+z.2))/2 ∧ (x+y+z.1-(x-y+z.2))/2 ≤ y+D)
  simp only [rectWV,mem_ofPred_eq,mem_Icc,zero_add]
  constructor <;> rintro ⟨⟨a,b⟩,⟨c,d⟩⟩ <;> exact
    ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩

theorem rectanglePatchCost {x y W g c : ℝ} {K : ℕ} (pK : 0 < K) (pW : 0 < W)
    (pg : 0 < g) (hg : g < 1) (entropy : (2:ℝ)^(2-g)=3)
    (patch : Patch g (rectWV x y W (K*W)) c) :
    (K:ℝ)^(1-g)*W^(2-g) ≤ c := by
  obtain ⟨I,J,iI,iJ,P,N,pl,nl,ps,ns,pd,nd,cross,cv,sp,sn,le⟩ := patch
  let U := fun i => translateTriangle (-x) (-y) (P i)
  let V := fun j => translateTriangle (-x) (-y) (N j)
  have p : Measure.QuasiMeasurePreserving (translatePoint x y) area area := by
    have : area.IsAddHaarMeasure := by unfold area; infer_instance
    exact (measurePreserving_add_left area (x+y,x-y)).quasiMeasurePreserving
  have ds : RectangleDissection U V 0 0 W (K*W) := by
    refine ⟨pl,nl,?_,?_,?_,?_,?_,?_⟩
    · exact fun i z h => (translatedRect x y W _ z).mpr (ps i ((translatedPos x y _ z).mp h))
    · exact fun i z h => (translatedRect x y W _ z).mpr (ns i ((translatedNeg x y _ z).mp h))
    · exact fun i j ne => Set.disjoint_left.mpr fun z a b =>
        Set.disjoint_left.mp (pd ne) ((translatedPos x y _ z).mp a) ((translatedPos x y _ z).mp b)
    · exact fun i j ne => Set.disjoint_left.mpr fun z a b =>
        Set.disjoint_left.mp (nd ne) ((translatedNeg x y _ z).mp a) ((translatedNeg x y _ z).mp b)
    · exact fun i j => Set.disjoint_left.mpr fun z a b =>
        Set.disjoint_left.mp (cross i j) ((translatedPos x y _ z).mp a) ((translatedNeg x y _ z).mp b)
    filter_upwards [p.ae cv] with z h hz
    rcases h ((translatedRect x y W _ z).mp hz) with u|v
    · obtain ⟨i,hi⟩ := Set.mem_iUnion.mp u
      exact Or.inl (Set.mem_iUnion.mpr ⟨i,(translatedPos x y _ z).mpr hi⟩)
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp v
    exact Or.inr (Set.mem_iUnion.mpr ⟨i,(translatedNeg x y _ z).mpr hi⟩)
  exact (rectangleCost pK pW pg hg entropy ds sp sn).trans le
