import ArticleOne.I4ContactoAngleSelect
open Real MeasureTheory Finset
open scoped Classical ENNReal
namespace I4Contacto.Angles
noncomputable section
variable {p q H : ℕ} {P L : ℝ}

def remainder (A : Atlas p q H P L) (a Y W D t : ℝ) :=
  {z : ℝ × ℝ | z.1 ∈ Set.Icc a (a+W) ∧ z.2 ∈ Set.Icc Y (Y+D) ∧
    Free A (a+W) (Y+D) t z.1 z.2}

lemma rect (x y w d : ℝ) (hw : 0 ≤ w) :
    area (Set.Icc x (x+w) ×ˢ Set.Icc y (y+d)) = ENNReal.ofReal (w*d) := by
  rw [area,Measure.prod_prod,volume_Icc,volume_Icc,add_sub_cancel_left,add_sub_cancel_left,
    ENNReal.ofReal_mul hw]

theorem boundary (A : Atlas p q H P L) (a Y W D t : ℝ) (hw : 0 ≤ W) (hd : 0 ≤ D)
    (ht : 0 ≤ t) :
    area (remainder A a Y W D t) ≤ area (interior A a Y W D t) +
      ENNReal.ofReal ((D+4*W)*t) := by
  let X := Set.Icc (a+W-t) (a+W-t+t) ×ˢ Set.Icc Y (Y+D)
  let B := Set.Icc a (a+W) ×ˢ Set.Icc Y (Y+2*t)
  let C := Set.Icc a (a+W) ×ˢ Set.Icc (Y+D-2*t) (Y+D-2*t+2*t)
  have sub : remainder A a Y W D t ⊆ interior A a Y W D t ∪ (X ∪ (B ∪ C)) := by
    rintro ⟨x,y⟩ ⟨⟨lx,ux⟩,⟨ly,uy⟩,f⟩
    dsimp only at *
    by_cases h : x ≤ a+W-t
    · by_cases l : Y+2*t ≤ y
      · by_cases u : y ≤ Y+D-2*t
        · exact Or.inl ⟨⟨lx,h⟩,⟨l,u⟩,f⟩
        exact Or.inr (Or.inr (Or.inr ⟨⟨lx,ux⟩,by dsimp [Set.mem_Icc];constructor <;> linarith⟩))
      exact Or.inr (Or.inr (Or.inl ⟨⟨lx,ux⟩,ly,(lt_of_not_ge l).le⟩))
    exact Or.inr (Or.inl ⟨⟨(lt_of_not_ge h).le,by dsimp;linarith⟩,ly,uy⟩)
  refine (measure_mono sub).trans ((measure_union_le _ _).trans (add_le_add le_rfl ?_))
  refine (measure_union_le _ _).trans ((add_le_add le_rfl (measure_union_le _ _)).trans ?_)
  unfold X B C
  rw [rect _ _ _ _ ht,rect _ _ _ _ hw,rect _ _ _ _ hw,
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact le_of_eq (congrArg ENNReal.ofReal (by ring))
