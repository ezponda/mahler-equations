import ArticleOne.I4ContactoAngleDyadicCover
open Real MeasureTheory Set Filter Topology
open scoped ENNReal Classical
namespace I4Contacto.Angles
noncomputable section

def parentSquare (u : GridSquare) := GridSquare.mk (u.level-1) (u.col/2) (u.row/2)

lemma parentLevel (u : GridSquare) (pos : 0 < u.level) : (parentSquare u).level < u.level := by
  dsimp [parentSquare]
  omega

lemma parentMesh (t : ℝ) (u : GridSquare) (pos : 0 < u.level) :
    mesh t (parentSquare u).level = 2*mesh t u.level := by
  have e : u.level = (parentSquare u).level+1 := by dsimp [parentSquare];omega
  unfold mesh
  rw [e,pow_succ]
  ring

lemma parentSub {t : ℝ} (pt : 0 < t) (u : GridSquare) (pos : 0 < u.level) :
    gridBox t u ⊆ gridBox t (parentSquare u) := by
  have a : 0 ≤ mesh t u.level := by unfold mesh;positivity
  have h (z : ℝ) (k : ℤ) (hz : z ∈ axis (mesh t u.level) k) :
      z ∈ axis (2*mesh t u.level) (k/2) := by
    have low : (↑(k/2):ℝ)*2 ≤ k := by exact_mod_cast Int.ediv_mul_le k (by decide : (2:ℤ) ≠ 0)
    have high : (k:ℝ)+1 ≤ (↑(k/2)+1)*2 := by
      exact_mod_cast (show k+1 ≤ (k/2+1)*2 by
        have := Int.lt_ediv_add_one_mul_self k (by decide : (0:ℤ)<2)
        omega)
    exact ⟨by nlinarith [hz.1,mul_le_mul_of_nonneg_right low a],
      by nlinarith [hz.2,mul_le_mul_of_nonneg_right high a]⟩
  intro z hz
  change _ ∧ _ at hz
  unfold gridBox
  rw [parentMesh t u pos]
  exact ⟨h _ _ hz.1,h _ _ hz.2⟩

lemma gridNonempty {t : ℝ} (pt : 0 < t) (u : GridSquare) :
    (gridBox t u).Nonempty := by
  let a := mesh t u.level
  have h : 0 ≤ a := by unfold a mesh;positivity
  exact ⟨(u.col*a,u.row*a),⟨⟨le_rfl,by nlinarith⟩,⟨le_rfl,by nlinarith⟩⟩⟩

theorem gridTouchesFrontier {t : ℝ} (pt : 0 < t) {F : Set (ℝ × ℝ)} (op : IsOpen F)
    {u : GridSquare} (sel : selected t F u) (pos : 0 < u.level) :
    ∃ z ∈ frontier F, ∀ w ∈ gridBox t u, dist w z ≤ 2*mesh t u.level := by
  let Q := gridBox t (parentSquare u)
  have sub : gridBox t u ⊆ Q := parentSub pt u pos
  obtain ⟨x,hx⟩ := gridNonempty pt u
  have bad : ¬ Q ⊆ F := fun h => sel.2 _ (parentLevel u pos) h sub
  obtain ⟨y,hy,yn⟩ := Set.not_subset.mp bad
  have connected : IsPreconnected Q := by
    unfold Q gridBox axis
    exact (convex_Icc _ _).isPreconnected.prod (convex_Icc _ _).isPreconnected
  have cov : Q ⊆ closure F ∪ Fᶜ := by
    intro z _
    by_cases h : z ∈ F
    · exact Or.inl (subset_closure h)
    exact Or.inr h
  obtain ⟨z,hq,hl,hr⟩ := isPreconnected_closed_iff.mp connected _ _ isClosed_closure op.isClosed_compl cov
    ⟨x,sub hx,subset_closure (sel.1 hx)⟩ ⟨y,hy,yn⟩
  refine ⟨z,?_,fun w hw => ?_⟩
  · rw [frontier,op.interior_eq]
    exact ⟨hl,hr⟩
  rw [← parentMesh t u pos]
  exact gridClose t _ (sub hw) hq
