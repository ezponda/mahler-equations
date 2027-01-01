import ArticleOne.I4ContactoAngleRectangleCost
open Real MeasureTheory Set Filter Topology
open scoped ENNReal
namespace I4Contacto.Angles
noncomputable section

structure GridSquare where
  level : ℕ
  col : ℤ
  row : ℤ
instance : Countable GridSquare :=
  Function.Injective.countable (f := fun z => (z.level,z.col,z.row))
    (by rintro ⟨a,b,c⟩ ⟨d,e,f⟩ h; simpa using h)

def mesh (t : ℝ) (n : ℕ) := t/(2:ℝ)^n

def axis (h : ℝ) (j : ℤ) := Icc ((j:ℝ)*h) (((j:ℝ)+1)*h)
def axisOpen (h : ℝ) (j : ℤ) := Ioo ((j:ℝ)*h) (((j:ℝ)+1)*h)

def gridBox (t : ℝ) (s : GridSquare) :=
  axis (mesh t s.level) s.col ×ˢ axis (mesh t s.level) s.row

def gridOpen (t : ℝ) (s : GridSquare) :=
  axisOpen (mesh t s.level) s.col ×ˢ axisOpen (mesh t s.level) s.row

lemma gridOpenSub (t : ℝ) (s : GridSquare) : gridOpen t s ⊆ gridBox t s :=
  fun _ h => ⟨Ioo_subset_Icc_self h.1,Ioo_subset_Icc_self h.2⟩

lemma commonAxis {x a : ℝ} (pa : 0 < a) {d : ℕ} (pd : 0 < d) {i j : ℤ}
    (hi : x ∈ axisOpen a i) (hj : x ∈ axisOpen (d*a) j) :
    axis a i ⊆ axis (d*a) j := by
  have eq : ⌊x/a⌋ = i := Int.floor_eq_iff.mpr
    ⟨(le_div_iff₀ pa).mpr hi.1.le,(div_lt_iff₀ pa).mpr hi.2⟩
  have e : ⌊x/(d*a)⌋ = j := by
    have p : 0 < (d:ℝ)*a := by positivity
    exact Int.floor_eq_iff.mpr ⟨(le_div_iff₀ p).mpr hj.1.le,(div_lt_iff₀ p).mpr hj.2⟩
  have e' : i/(d:ℤ) = j := by
    rw [show x/(d*a)=(x/a)/d by ring,Int.floor_div_natCast,eq] at e
    exact e
  have op : (0:ℤ) < d := by exact_mod_cast pd
  have l := Int.ediv_mul_le i op.ne'
  have r := Int.lt_ediv_add_one_mul_self i op
  rw [e'] at l r
  have l' : (j:ℝ)*d ≤ i := by exact_mod_cast l
  have r' : (i:ℝ)+1 ≤ (j+1:ℝ)*d := by exact_mod_cast (show i+1 ≤ (j+1)*(d:ℤ) by omega)
  intro z hz
  exact ⟨(by nlinarith only [mul_le_mul_of_nonneg_right l' pa.le,hz.1]),
    by nlinarith only [mul_le_mul_of_nonneg_right r' pa.le,hz.2]⟩

lemma intersectGrid {t : ℝ} (pt : 0 < t) (u v : GridSquare) (le : u.level ≤ v.level)
    {z : ℝ × ℝ} (zu : z ∈ gridOpen t u) (zv : z ∈ gridOpen t v) :
    gridBox t v ⊆ gridBox t u := by
  let d := 2^(v.level-u.level)
  have pd : 0 < d := by positivity
  have e : mesh t u.level = (d:ℝ)*mesh t v.level := by
    unfold mesh d
    rw [Nat.cast_pow]
    have e : (2:ℝ)^v.level = 2^(v.level-u.level)*2^u.level := by
      rw [← pow_add,Nat.sub_add_cancel le]
    rw [e]
    field_simp
    norm_num
  have pa : 0 < mesh t v.level := by unfold mesh;positivity
  unfold gridBox
  rw [e]
  exact fun _ h => ⟨commonAxis pa pd zv.1 (by simpa only [e] using zu.1) h.1,
    commonAxis pa pd zv.2 (by simpa only [e] using zu.2) h.2⟩

def selected (t : ℝ) (F : Set (ℝ × ℝ)) (u : GridSquare) :=
  gridBox t u ⊆ F ∧ ∀ v, v.level < u.level → gridBox t v ⊆ F → ¬ gridBox t u ⊆ gridBox t v

theorem selectedDisjoint {t : ℝ} (pt : 0 < t) (F : Set (ℝ × ℝ)) :
    Pairwise (Function.onFun Disjoint (fun u : {u // selected t F u} => gridOpen t u.val)) := by
  intro u v ne
  apply Set.disjoint_left.mpr
  intro z a b
  rcases lt_trichotomy u.val.level v.val.level with h|h|h
  · exact v.property.2 u.val h u.property.1 (intersectGrid pt _ _ h.le a b)
  · apply ne
    apply Subtype.ext
    have e₁ (x : ℝ) (i : ℤ) (q : x ∈ axisOpen (mesh t u.val.level) i) :
        ⌊x/mesh t u.val.level⌋ = i := by
      have p : 0 < mesh t u.val.level := by unfold mesh;positivity
      exact Int.floor_eq_iff.mpr ⟨(le_div_iff₀ p).mpr q.1.le,(div_lt_iff₀ p).mpr q.2⟩
    have b₁ : z.1 ∈ axisOpen (mesh t u.val.level) v.val.col := by rw [h]; exact b.1
    have b₂ : z.2 ∈ axisOpen (mesh t u.val.level) v.val.row := by rw [h]; exact b.2
    have e := (e₁ z.1 u.val.col a.1).symm.trans (e₁ z.1 v.val.col b₁)
    have f := (e₁ z.2 u.val.row a.2).symm.trans (e₁ z.2 v.val.row b₂)
    obtain ⟨⟨a,b,c⟩,hu⟩ := u
    obtain ⟨⟨d,e',f'⟩,hv⟩ := v
    exact GridSquare.mk.injEq .. |>.mpr ⟨h,e,f⟩
  exact u.property.2 v.val h v.property.1 (intersectGrid pt _ _ h.le b a)
