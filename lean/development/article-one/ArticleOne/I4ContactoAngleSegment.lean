import ArticleOne.I4ContactoAngleRegion
open Real Finset
open scoped Classical
namespace I4Contacto.Angles
variable {p q : ℕ} {P L : ℝ}

lemma connectedBand {α : Type} (s : Finset α) (R : α → Set ℝ)
    (closed : ∀ i ∈ s, IsClosed (R i))
    (dis : ∀ i ∈ s, ∀ j ∈ s, ∀ x ∈ R i, x ∈ R j → i=j)
    {l r : ℝ} (lr : l ≤ r)
    (all : ∀ x ∈ Set.Icc l r, ∃ i ∈ s, x ∈ R i) :
    ∃ i ∈ s, Set.Icc l r ⊆ R i := by
  obtain ⟨i,hi,h⟩ := all l ⟨le_rfl,lr⟩
  let V := ⋃ j ∈ s.erase i, R j
  have cv : IsClosed V := isClosed_biUnion_finset fun j hj => closed j (mem_erase.mp hj).2
  have cov : Set.Icc l r ⊆ R i ∪ V := by
    intro x hx
    obtain ⟨j,hj,b⟩ := all x hx
    by_cases e : j=i
    · exact Or.inl (e ▸ b)
    exact Or.inr (Set.mem_iUnion₂.mpr ⟨j,mem_erase.mpr ⟨e,hj⟩,b⟩)
  refine ⟨i,hi,?_⟩
  intro x hx
  by_contra no
  obtain ⟨y,_,u,v⟩ := isPreconnected_closed_iff.mp isPreconnected_Icc _ _
    (closed i hi) cv cov ⟨l,⟨le_rfl,lr⟩,h⟩ ⟨x,hx,(cov hx).resolve_left no⟩
  obtain ⟨j,hj,b⟩ := Set.mem_iUnion₂.mp v
  exact (mem_erase.mp hj).1 (dis j (mem_erase.mp hj).2 i hi y b u)

noncomputable def clipped (w : Witness p q) (P L U V : ℝ) : Triangle :=
  let a := min U (w.i*log p+P)
  let b := min V (w.j*log q+P)
  let c := log (|ratio w| * L)
  ⟨c,a-b,a+b-c⟩

theorem segment (s : Finset ℝ) (w : ℝ → Witness p q) (eq : ∀ i ∈ s, ratio (w i) = i)
    (cop : p.Coprime q) (hp : 0 < p) (hq : 0 < q)
    {H : ℕ} (size : ∀ i ∈ s, (w i).b ≤ H^2)
    (gap : 2*(exp P)^2*((H:ℝ)^2)^2 < L)
    {l r z U V : ℝ} (lr : l ≤ r) (u : r ≤ U) (v : z-l ≤ V)
    (nz : ∀ i ∈ s, i ≠ 0)
    (all : ∀ x ∈ Set.Icc l r, ∃ i ∈ s, region (w i) P L x (z-x)) :
    ∃ i ∈ s, r-l ≤ (clipped (w i) P L U V).leg ∧
      ∀ x ∈ Set.Icc l r, region (w i) P L x (z-x) := by
  let R (i : ℝ) := {x : ℝ | region (w i) P L x (z-x)}
  have closed (i) (_ : i ∈ s) : IsClosed (R i) := by
    unfold R region
    simp only [add_sub_cancel]
    exact (isClosed_le continuous_id continuous_const).inter
      ((isClosed_le (continuous_const.sub continuous_id) continuous_const).inter
        (isClosed_le (continuous_const (y := |ratio (w i)| * L)) (continuous_const (y := exp z))))
  have dis (i) (hi : i ∈ s) (j) (hj : j ∈ s) (x) (a : x ∈ R i) (b : x ∈ R j) : i=j :=
    (eq i hi).symm.trans ((separate cop hp hq _ _ (size i hi) (size j hj) gap a b).trans (eq j hj))
  obtain ⟨i,hi,h⟩ := connectedBand s R closed dis lr all
  refine ⟨i,hi,?_,fun _ hx => h hx⟩
  have a : region (w i) P L r (z-r) := h ⟨lr,le_rfl⟩
  have b : region (w i) P L l (z-l) := h ⟨le_rfl,lr⟩
  have pos : 0 < L := lt_of_le_of_lt (by positivity) gap
  have cost := b.2.2
  rw [add_sub_cancel] at cost
  have lo := (log_le_iff_le_exp (mul_pos (abs_pos.mpr ((eq i hi).trans_ne (nz i hi))) pos)).mpr cost
  dsimp [clipped]
  linarith [le_min u a.1,le_min v b.2.1]
