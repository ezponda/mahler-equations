import ArticleOne.I4ContactoAngleSquareCost
open Real MeasureTheory Set
open scoped ENNReal
namespace I4Contacto.Angles
noncomputable section

def moveX (x : ℝ) (T : Triangle) : Triangle := ⟨T.c+x,T.v+x,T.leg⟩
def shiftX (x : ℝ) (z : ℝ × ℝ) : ℝ × ℝ := (z.1-x,z.2-x)

lemma movePos (x : ℝ) (T : Triangle) (z : ℝ × ℝ) :
    z ∈ posSet (moveX x T) ↔ shiftX x z ∈ posSet T := by
  change _ ∧ |z.2-(T.v+x)| < _ ↔ _ ∧ |z.2-x-T.v| < _
  rw [show z.2-(T.v+x)=z.2-x-T.v by ring]
  constructor <;> rintro ⟨a,b⟩ <;> (dsimp [moveX,shiftX] at *;exact ⟨by linarith,by linarith⟩)

lemma moveNeg (x : ℝ) (T : Triangle) (z : ℝ × ℝ) :
    z ∈ negSet (moveX x T) ↔ shiftX x z ∈ negSet T := by
  change _ ∧ |z.2-(T.v+x)| < _ ↔ _ ∧ |z.2-x-T.v| < _
  rw [show z.2-(T.v+x)=z.2-x-T.v by ring]
  constructor <;> rintro ⟨a,b⟩ <;> (dsimp [moveX,shiftX] at *;exact ⟨by linarith,by linarith⟩)

lemma moveRect (x W D : ℝ) (z : ℝ × ℝ) :
    z ∈ rectWV x 0 W D ↔ shiftX x z ∈ rectWV 0 0 W D := by
  change ((_ ∧ _) ∧ (_ ∧ _)) ↔ ((_ ∧ _) ∧ (_ ∧ _))
  simp only [rectWV,shiftX,mem_ofPred_eq,mem_Icc,zero_add]
  constructor <;> rintro ⟨⟨a,b⟩,⟨c,d⟩⟩ <;> exact
    ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩

lemma strictX {F : Set (ℝ × ℝ)} {x y W D : ℝ} (op : IsOpen F) (sub : F ⊆ rectWV x y W D)
    {z : ℝ × ℝ} (h : z ∈ F) : x < (z.1+z.2)/2 ∧ (z.1+z.2)/2 < x+W := by
  obtain ⟨δ,pδ,ball⟩ := Metric.isOpen_iff.mp op z h
  have move (a : ℝ) (b : |a| < δ) : (z.1+a,z.2) ∈ F := by
    apply ball
    rw [Metric.mem_ball,Prod.dist_eq,Real.dist_eq]
    simp only [dist_self,max_lt_iff]
    exact ⟨by simpa using b,pδ⟩
  have lo := sub (move (-δ/2) (by rw [abs_of_neg (by linarith)];linarith))
  have hi := sub (move (δ/2) (by rw [abs_of_pos (by linarith)];linarith))
  exact ⟨by linarith [lo.1.1],by linarith [hi.1.2]⟩

lemma columnIndex {K : ℕ} (pK : 0 < K) {W x : ℝ} (pW : 0 < W) (lo : 0 ≤ x)
    (hi : x ≤ K*W) : ∃ j : Fin K, (j:ℝ)*W ≤ x ∧ x ≤ (j+1:ℝ)*W := by
  let k := ⌊x/W⌋₊
  have kl : (k:ℝ)*W ≤ x := (le_div_iff₀ pW).mp (Nat.floor_le (div_nonneg lo pW.le))
  have ku : x < ((k:ℝ)+1)*W := (div_lt_iff₀ pW).mp (Nat.lt_floor_add_one _)
  by_cases lt : k < K
  · exact ⟨⟨k,lt⟩,kl,ku.le⟩
  have q : K-1 < K := by omega
  have t : ((K-1:ℕ):ℝ)+1 = K := by rw [Nat.cast_sub (by omega)];simp
  refine ⟨⟨K-1,q⟩,?_,?_⟩
  · exact (mul_le_mul_of_nonneg_right (by exact_mod_cast (show K-1 ≤ k by omega)) pW.le).trans kl
  simpa only [Fin.val_mk,t] using hi

theorem rectangleCost {ι κ : Type} [Countable ι] [Countable κ] {P : ι → Triangle}
    {N : κ → Triangle} {W g : ℝ} {K : ℕ} (pK : 0 < K) (pW : 0 < W)
    (pg : 0 < g) (hg : g < 1) (entropy : (2:ℝ)^(2-g)=3)
    (ds : RectangleDissection P N 0 0 W (K*W))
    (sp : Summable fun i => (P i).leg^(2-g)) (sn : Summable fun j => (N j).leg^(2-g)) :
    (K:ℝ)^(1-g)*W^(2-g) ≤ ∑' j, (N j).leg^(2-g) := by
  let a := fun j : Fin K => (j:ℝ)*W
  let U := fun i : Fin K × ι => moveX (a i.1) (P i.2)
  let V := fun i : Fin K × κ => moveX (a i.1) (N i.2)
  have ps (j : Fin K) (i : ι) : posSet (U (j,i)) ⊆ rectWV (a j) 0 W (K*W) :=
    fun z hz => (moveRect _ _ _ z).mpr (ds.pSub i ((movePos _ _ z).mp hz))
  have ns (j : Fin K) (i : κ) : negSet (V (j,i)) ⊆ rectWV (a j) 0 W (K*W) :=
    fun z hz => (moveRect _ _ _ z).mpr (ds.nSub i ((moveNeg _ _ z).mp hz))
  have sub (j : Fin K) : rectWV (a j) 0 W (K*W) ⊆ rectWV 0 0 (K*W) (K*W) := by
    intro z h
    have le : (j:ℝ)+1 ≤ K := by exact_mod_cast Nat.succ_le_of_lt j.isLt
    refine ⟨⟨(by positivity : 0 ≤ a j).trans h.1.1,?_⟩,h.2⟩
    exact h.1.2.trans (by dsimp [a]; nlinarith [mul_le_mul_of_nonneg_right le pW.le])
  have no (j k : Fin K) (ne : j ≠ k) (v : ℝ)
      (u : a j < v ∧ v < a j+W) (w : a k < v ∧ v < a k+W) : False := by
    rcases lt_or_gt_of_ne ne with a₀|a₀
    · have h : (j:ℝ)+1 ≤ k := by exact_mod_cast Nat.succ_le_of_lt a₀
      dsimp [a] at u w
      nlinarith only [u.2,w.1,mul_le_mul_of_nonneg_right h pW.le]
    have h : (k:ℝ)+1 ≤ j := by exact_mod_cast Nat.succ_le_of_lt a₀
    dsimp [a] at u w
    nlinarith only [u.1,w.2,mul_le_mul_of_nonneg_right h pW.le]
  have qt (j : Fin K) : Measure.QuasiMeasurePreserving (shiftX (a j)) area area := by
    have : area.IsAddHaarMeasure := by unfold area; infer_instance
    have e : shiftX (a j) = fun z : ℝ × ℝ => (-(a j),-(a j))+z := by
      funext z
      ext <;> simp [shiftX,sub_eq_add_neg,add_comm]
    rw [e]
    exact (measurePreserving_add_left area (-(a j),-(a j))).quasiMeasurePreserving
  have coverAll := ae_all_iff.mpr (fun j => (qt j).ae ds.cover)
  have ds' : RectangleDissection U V 0 0 (K*W) (K*W) := by
    refine ⟨fun i => ds.pl _,fun j => ds.nl _,fun ⟨j,i⟩ => (ps j i).trans (sub j),
      fun ⟨j,i⟩ => (ns j i).trans (sub j),?_,?_,?_,?_⟩
    · rintro ⟨j,i⟩ ⟨k,l⟩ ne
      apply Set.disjoint_left.mpr
      intro z x y
      by_cases e : j=k
      · subst k
        exact Set.disjoint_left.mp (ds.positiveDisjoint (fun h => ne (Prod.ext rfl h)))
          ((movePos _ _ z).mp x) ((movePos _ _ z).mp y)
      exact no j k e _ (strictX (isOpenPos _) (ps j i) x) (strictX (isOpenPos _) (ps k l) y)
    · rintro ⟨j,i⟩ ⟨k,l⟩ ne
      apply Set.disjoint_left.mpr
      intro z x y
      by_cases e : j=k
      · subst k
        exact Set.disjoint_left.mp (ds.negativeDisjoint (fun h => ne (Prod.ext rfl h)))
          ((moveNeg _ _ z).mp x) ((moveNeg _ _ z).mp y)
      exact no j k e _ (strictX (isOpenNeg _) (ns j i) x) (strictX (isOpenNeg _) (ns k l) y)
    · rintro ⟨j,i⟩ ⟨k,l⟩
      apply Set.disjoint_left.mpr
      intro z x y
      by_cases e : j=k
      · subst k
        exact Set.disjoint_left.mp (ds.cross i l) ((movePos _ _ z).mp x) ((moveNeg _ _ z).mp y)
      exact no j k e _ (strictX (isOpenPos _) (ps j i) x) (strictX (isOpenNeg _) (ns k l) y)
    filter_upwards [coverAll] with z h hz
    obtain ⟨j,lo,hi⟩ := columnIndex pK pW (by exact hz.1.1) (by simpa using hz.1.2)
    have r : z ∈ rectWV (a j) 0 W (K*W) := ⟨⟨lo,by dsimp [a];linarith⟩,hz.2⟩
    rcases h j ((moveRect _ _ _ z).mp r) with u|v
    · obtain ⟨i,hi⟩ := Set.mem_iUnion.mp u
      exact Or.inl (Set.mem_iUnion.mpr ⟨(j,i),(movePos _ _ z).mpr hi⟩)
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp v
    exact Or.inr (Set.mem_iUnion.mpr ⟨(j,i),(moveNeg _ _ z).mpr hi⟩)
  have sumPos : Summable fun i => (U i).leg^(2-g) :=
    (hasSum_fintype (fun _ : Fin K => (1:ℝ))).summable.mul_of_nonneg sp
      (fun _ => zero_le_one) (fun i => rpow_nonneg (ds.pl i).le _) |>.congr (by intro i; simp [U,moveX])
  have sumNeg : Summable fun j => (V j).leg^(2-g) :=
    (hasSum_fintype (fun _ : Fin K => (1:ℝ))).summable.mul_of_nonneg sn
      (fun _ => zero_le_one) (fun i => rpow_nonneg (ds.nl i).le _) |>.congr (by intro j; simp [V,moveX])
  have a₀ := squareCost (show 0 < (K:ℝ)*W by positivity) pg hg entropy ds' sumPos sumNeg
  rw [sumNeg.tsum_prod,tsum_fintype (L:=SummationFilter.unconditional _),mul_rpow (by positivity) pW.le] at a₀
  simp only [V,moveX,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at a₀
  have eq : (K:ℝ)^(2-g) = K*(K:ℝ)^(1-g) := by
    rw [show 2-g=1+(1-g) by ring,rpow_add (by positivity),rpow_one]
  rw [eq,mul_assoc] at a₀
  exact le_of_mul_le_mul_left a₀ (by exact_mod_cast pK)
