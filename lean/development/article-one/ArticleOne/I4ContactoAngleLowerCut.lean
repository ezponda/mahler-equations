import ArticleOne.I4ContactoAngleComplement
open Real MeasureTheory Set
open scoped ENNReal
namespace I4Contacto.Angles
noncomputable section

/-- After an upper cut the closed piece is again a closed positive triangle. -/
theorem upperCuts (a b c U V : ℝ) :
    {z : ℝ × ℝ | z.1 ≤ a ∧ z.2 ≤ b ∧ c ≤ z.1+z.2 ∧ z.1 ≤ U ∧ z.2 ≤ V} =
      triXY (min a U) (min b V) (min a U+min b V-c) := by
  ext z
  change _ ↔ z.1 ≤ min a U ∧ z.2 ≤ min b V ∧ min a U + min b V - (min a U + min b V-c) ≤ z.1+z.2
  rw [show min a U+min b V-(min a U+min b V-c)=c by ring,le_min_iff,le_min_iff]
  simp only [Set.mem_ofPred_eq]
  tauto

def leftBox (a b l x : ℝ) :=
  Icc (max x (a-l)) a ×ˢ Icc (b-(max x (a-l)-(a-l))) b

def leftLeg (a l x : ℝ) := a-max x (a-l)

theorem leftCut {a b l x : ℝ} (p : 0 ≤ l) (q : x ≤ a) :
    triXY a b l ∩ {z | x ≤ z.1} =
      triXY a (b-(max x (a-l)-(a-l))) (leftLeg a l x) ∪ leftBox a b l x := by
  let X := max x (a-l)
  have x₀ : x ≤ X := le_max_left _ _
  have x₁ : a-l ≤ X := le_max_right _ _
  have x₂ : X ≤ a := max_le q (by linarith)
  ext z
  change (z.1 ≤ a ∧ z.2 ≤ b ∧ a+b-l ≤ z.1+z.2) ∧ x ≤ z.1 ↔
    (z.1 ≤ a ∧ z.2 ≤ b-(X-(a-l)) ∧ a+(b-(X-(a-l)))-(a-X) ≤ z.1+z.2) ∨
      (X ≤ z.1 ∧ z.1 ≤ a) ∧ (b-(X-(a-l)) ≤ z.2 ∧ z.2 ≤ b)
  constructor
  · rintro ⟨⟨u,v,w⟩,h⟩
    by_cases small : z.2 ≤ b-(X-(a-l))
    · exact Or.inl ⟨u,small,by linarith⟩
    exact Or.inr ⟨⟨max_le h (by linarith),u⟩,⟨le_of_not_ge small,v⟩⟩
  rintro (⟨u,v,w⟩|⟨⟨u,v⟩,⟨w,z⟩⟩)
  · exact ⟨⟨u,by linarith,by linarith⟩,by linarith⟩
  exact ⟨⟨v,z,by linarith⟩,by linarith⟩

def bottomBox (a b l y : ℝ) :=
  Icc (a-(max y (b-l)-(b-l))) a ×ˢ Icc (max y (b-l)) b

def bottomLeg (b l y : ℝ) := b-max y (b-l)

theorem bottomCut {a b l y : ℝ} (p : 0 ≤ l) (q : y ≤ b) :
    triXY a b l ∩ {z | y ≤ z.2} =
      triXY (a-(max y (b-l)-(b-l))) b (bottomLeg b l y) ∪ bottomBox a b l y := by
  let f : ℝ × ℝ → ℝ × ℝ := Prod.swap
  have e := congrArg (fun s : Set (ℝ × ℝ) => f ⁻¹' s) (leftCut (a:=b) (b:=a) p q)
  have tri (a b l : ℝ) : f ⁻¹' triXY a b l = triXY b a l := by
    ext z
    constructor <;> rintro ⟨u,v,w⟩ <;> exact ⟨v,u,by dsimp [f] at *;linarith⟩
  rw [preimage_inter,preimage_union,tri,tri] at e
  have swap_prod (r s : Set ℝ) : f ⁻¹' (r ×ˢ s) = s ×ˢ r := by
    ext z
    exact and_comm
  simpa only [triXY,bottomBox,leftBox,bottomLeg,leftLeg,swap_prod,f,preimage_ofPred_eq,
    Prod.fst_swap] using e

lemma leftBoxSize {a l x lam W : ℝ} (p : 0 ≤ l) (q : x ≤ a) (border : x-(a-l) ≤ lam*W)
    (pa : 0 ≤ lam*W) :
    0 ≤ max x (a-l)-(a-l) ∧ max x (a-l)-(a-l) ≤ min l (lam*W) ∧
      0 ≤ leftLeg a l x ∧ leftLeg a l x ≤ l := by
  have r := max_le q (by linarith : a-l ≤ a)
  have t := max_le (by linarith : x ≤ a-l+lam*W) (by linarith : a-l ≤ a-l+lam*W)
  exact ⟨by linarith [le_max_right x (a-l)],le_min (by linarith) (by linarith),
    by unfold leftLeg;linarith,by unfold leftLeg;linarith [le_max_right x (a-l)]⟩
