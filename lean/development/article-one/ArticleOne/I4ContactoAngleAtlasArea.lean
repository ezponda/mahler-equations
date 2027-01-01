import ArticleOne.I4ContactoAnglePackingNormalize
open Real MeasureTheory Set Finset
open scoped ENNReal Classical
namespace I4Contacto.Angles
noncomputable section

def upperX {p q : ℕ} (w : Witness p q) (P U : ℝ) := min U (w.i*log p+P)
def upperY {p q : ℕ} (w : Witness p q) (P V : ℝ) := min V (w.j*log q+P)

lemma clippedRegion {p q : ℕ} (w : Witness p q) {P L U V : ℝ} (pos : 0 < |ratio w| * L)
    (z : ℝ × ℝ) :
    z ∈ triXY (upperX w P U) (upperY w P V) (clipped w P L U V).leg ↔
      z.1 ≤ U ∧ z.2 ≤ V ∧ region w P L z.1 z.2 := by
  change z.1 ≤ min U (w.i*log p+P) ∧ z.2 ≤ min V (w.j*log q+P) ∧
    min U (w.i*log p+P)+min V (w.j*log q+P)-
        (min U (w.i*log p+P)+min V (w.j*log q+P)-log (|ratio w| * L)) ≤ z.1+z.2 ↔ _
  rw [show ∀ x : ℝ, x-(x-log (|ratio w| * L))=log (|ratio w| * L) by intro x;ring,
    log_le_iff_le_exp pos,le_min_iff,le_min_iff]
  unfold region
  tauto

lemma remainderMeasure {p q H : ℕ} {P L : ℝ} (A : Atlas p q H P L)
    (pl : 0 < L) (x Y W D t : ℝ) :
    let a := fun i => upperX (A.w i) P (x+W)
    let b := fun i => upperY (A.w i) P (Y+D)
    let l := fun i => (clipped (A.w i) P L (x+W) (Y+D)).leg
    let u := A.s.filter fun i => t ≤ l i ∧ x ≤ a i ∧ Y ≤ b i
    area (remainder A x Y W D t) = area (complement x Y W D u a b l) := by
  dsimp only
  let a := fun i => upperX (A.w i) P (x+W)
  let b := fun i => upperY (A.w i) P (Y+D)
  let l := fun i => (clipped (A.w i) P L (x+W) (Y+D)).leg
  let u := A.s.filter fun i => t ≤ l i ∧ x ≤ a i ∧ Y ≤ b i
  have pos (i) (hi : i ∈ A.s) : 0 < |ratio (A.w i)| * L := by
    rw [A.eq i hi]
    exact mul_pos (abs_pos.mpr (A.nz i hi)) pl
  have eq : remainder A x Y W D t =
      Icc x (x+W) ×ˢ Icc Y (Y+D) \ ⋃ i ∈ u, triXY (a i) (b i) (l i) := by
    ext z
    constructor
    · rintro ⟨r,s,f⟩
      refine ⟨⟨r,s⟩,fun h => ?_⟩
      obtain ⟨i,hi,k⟩ := Set.mem_iUnion₂.mp h
      obtain ⟨hi,hl,_,_⟩ := mem_filter.mp hi
      exact f i hi hl ((clippedRegion _ (pos i hi) z).mp k).2.2
    rintro ⟨⟨r,s⟩,n⟩
    refine ⟨r,s,fun i hi hl k => ?_⟩
    have e : z ∈ triXY (a i) (b i) (l i) := (clippedRegion _ (pos i hi) z).mpr ⟨r.2,s.2,k⟩
    exact n (Set.mem_iUnion₂.mpr ⟨i,mem_filter.mpr ⟨hi,hl,r.1.trans e.1,s.1.trans e.2.1⟩,e⟩)
  change area (remainder A x Y W D t) = area (complement x Y W D u a b l)
  rw [eq]
  apply le_antisymm ?_ (measure_mono ?_)
  · apply measure_mono_ae
    filter_upwards [closedRectAE x Y W D] with z h e
    exact ⟨h e.1,e.2⟩
  exact fun z h => ⟨⟨Ioo_subset_Icc_self h.1.1,Ioo_subset_Icc_self h.1.2⟩,h.2⟩

theorem atlasArea {g : ℝ} (pg : 0 < g) (hg : g < 1) (entropy : (2:ℝ)^(2-g)=3) :
    ∃ (K : ℕ) (lam eta₀ c : ℝ), 1 < K ∧ 0 < lam ∧ lam < 1 ∧ 0 < eta₀ ∧ 0 < c ∧
      ∀ {p q H : ℕ} {P L : ℝ} (A : Atlas p q H P L) (pL : 0 < L)
        (sep : ∀ i ∈ A.s, ∀ j ∈ A.s, i ≠ j → ∀ x y,
           region (A.w i) P L x y → region (A.w j) P L x y → False)
        (pos : ∀ i ∈ A.s, ∀ x y, region (A.w i) P L x y → 0 < x)
        (Y W eta : ℝ), 0 < W → 0 < eta → eta ≤ 1 → eta < eta₀ →
        ENNReal.ofReal (c*W*(K*W)*eta^g) ≤ area (remainder A (lam*W) Y W (K*W) (eta*W)) := by
  have pC : 0 < packingConstant g := by
    unfold packingConstant
    have q : 0 < (1-(2:ℝ)^(-(1-g)))⁻¹ := inv_pos.mpr (sub_pos.mpr
      (rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)))
    have T := thinConstantPos hg
    have l := log_pos (by norm_num : (1:ℝ)<2)
    positivity
  obtain ⟨K,lam,eta₀,c,k,pLam,lam1,pη,pc,choice⟩ := chooseAreaConstants pC hg
  have pk : (0:ℝ) < K := by positivity
  refine ⟨K,lam,eta₀,c/K,k,pLam,lam1,pη,div_pos pc pk,?_⟩
  intro p q H P L A pL sep pos Y W eta pW pe eW e₀
  let x := lam*W
  let D := (K:ℝ)*W
  let t := eta*W
  let a := fun i => upperX (A.w i) P (x+W)
  let b := fun i => upperY (A.w i) P (Y+D)
  let l := fun i => (clipped (A.w i) P L (x+W) (Y+D)).leg
  let u := A.s.filter fun i => t ≤ l i ∧ x ≤ a i ∧ Y ≤ b i
  have pl (i) (hi : i ∈ A.s) : 0 < |ratio (A.w i)| * L := by
    rw [A.eq i hi]
    exact mul_pos (abs_pos.mpr (A.nz i hi)) pL
  have bound (i) (hi : i ∈ u) :
      x ≤ a i ∧ a i ≤ x+W ∧ Y ≤ b i ∧ b i ≤ Y+D ∧ 0 ≤ a i-l i := by
    obtain ⟨hi',h,v,w⟩ := mem_filter.mp hi
    have ll : 0 ≤ l i := (by positivity : 0 ≤ t).trans h
    have m : (a i-l i,b i) ∈ triXY (a i) (b i) (l i) :=
      ⟨sub_le_self _ ll,le_rfl,by dsimp;ring_nf; rfl⟩
    have e := (clippedRegion (A.w i) (pl i hi') (a i-l i,b i)).mp m
    exact ⟨v,min_le_left _ _,w,min_le_left _ _,(pos i hi' _ _ e.2.2).le⟩
  have no : (u : Set ℝ).PairwiseDisjoint fun i => triXY (a i) (b i) (l i) := by
    intro i hi j hj ne
    apply Set.disjoint_left.mpr
    intro z h v
    exact sep i (filter_subset _ _ hi) j (filter_subset _ _ hj) ne z.1 z.2
      ((clippedRegion _ (pl i (filter_subset _ _ hi)) z).mp h).2.2
      ((clippedRegion _ (pl j (filter_subset _ _ hj)) z).mp v).2.2
  have est := packingNormalize (Nat.zero_le _ |>.trans_lt k) pW pLam lam1.le pe eW pg hg entropy u a b l
    (fun i hi => (mem_filter.mp hi).2.1) bound no
  have low := choice eta _ pe e₀ est
  change c ≤ (area (complement x Y W D u a b l)).toReal/(W^2*eta^g) at low
  have v := (le_div_iff₀ (by positivity : 0 < W^2*eta^g)).mp low
  have e : area (remainder A x Y W D t) = area (complement x Y W D u a b l) :=
    remainderMeasure A pL _ _ _ _ _
  have f : area (complement x Y W D u a b l) ≠ ∞ := by
    refine ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((measure_mono ?_).trans (rect x Y W D pW.le).le)
    exact fun _ h => ⟨Ioo_subset_Icc_self h.1.1,Ioo_subset_Icc_self h.1.2⟩
  rw [e,← ENNReal.ofReal_toReal f]
  apply ENNReal.ofReal_le_ofReal
  have h : c/(K:ℝ)*W*(K*W)*eta^g = c*(W^2*eta^g) := by field_simp
  exact h.le.trans v
