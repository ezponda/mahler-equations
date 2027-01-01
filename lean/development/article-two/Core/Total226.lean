import Core.Order226
noncomputable section
namespace II226
open II222 II107 II195 Polynomial Finset Cardinal
open scoped Classical
variable {K : Type} [Field K] [CharZero K] [Algebra K ℂ] [IsAlgClosed K] {q : ℕ}
variable (t : System K q) (x : K)
def vertex (d : Lab q) :=
  d ∈ t.S ∧ t.A d ≠ 0 ∧ ∃ w : ℕ → ℝ,
    (∀ a b, 0 < a → 0 < b → w (a*b) = w a + w b) ∧
    ∀ e ∈ t.S, t.A e ≠ 0 → e ≠ d → w e.val < w d.val
def vertices := t.S.filter (vertex t)
theorem finite (hq : 2 ≤ q) (hx : disk x) (d : Lab q) (h : ℕ) :
    {n : Lab q | point q x h n ∈ (t.A d).roots.toFinset}.Finite := by
  apply Set.Finite.preimage (f := point q x h) _ (t.A d).roots.toFinset.finite_toSet
  exact (show Function.Injective (point q x h) from fun a b e =>
    (Prod.mk.inj (show (h,a) = (h,b) from inj hq x hx e)).2).injOn
def sites (hx : disk x) (d : Lab q) (h : ℕ) := (finite t x t.hq hx d h).toFinset
theorem loss (hx : disk x) (nv : (vertices t).Nonempty) :
    let cost := fun h d => ∑ n ∈ sites t x hx d h, (t.A d).rootMultiplicity (point q x h n)
    let L := sSup (Set.range fun N : ℕ => ∑ h ∈ range N, (vertices t).inf' nv (cost h))
    let v := fun i : Obs q => jets t.f (x^i.1.val) i.2
    (∀ d ∈ vertices t, L ≤ (t.A d).natDegree) ∧
    (∃ T : Set (Obs q), #(↥(Tᶜ : Set (Obs q))) ≤ L ∧ AlgebraicIndependent K
      (fun i : T => v i.val)) ∧
    (∀ n : ℕ, ∀ u : Fin n ↪ Obs q, (n : Cardinal) ≤
      Algebra.trdeg K (IntermediateField.adjoin K (Set.range (v ∘ u))) + L) := by
  have pq : 0 < q := lt_of_lt_of_le (by decide) t.hq
  have nz (h : ℕ) (n : Lab q) : point q x h n ≠ 0 := by
    have H := (power hx _ (Nat.mul_pos (pow_pos pq h) n.property.1)).1
    intro e
    unfold point at e
    rw [e,map_zero,norm_zero] at H
    exact H.false
  have ve (d) (hd : d ∈ vertices t) : vertex t d := (mem_filter.mp hd).2
  let w (d : Lab q) := if hd : d ∈ vertices t then (ve d hd).2.2.choose else (fun _ : ℕ => (0:ℝ))
  have cover (d) (hd : d ∈ vertices t) (h n) (r : (t.A d).rootMultiplicity (point q x h n) ≠ 0) :
      n ∈ sites t x hx d h := by
    have ne := (ve d hd).2.1
    simp [sites,mem_roots ne]
    exact (rootMultiplicity_pos ne).mp (Nat.pos_of_ne_zero r)
  let v (h : ℕ) (i : Obs q) := jets t.f (point q x h i.1) i.2
  suffices (∀ d ∈ vertices t, ∀ h n j, (t.A d).rootMultiplicity (point q x h n) ≤ j →
      (rows t x h (n,j)).2 (dest n d,j-(t.A d).rootMultiplicity (point q x h n)) ≠ 0) ∧
    (∀ d ∈ vertices t, ∀ h n a j k, (rows t x h (a,k)).2 (dest n d,j) ≠ 0 →
      w d n.val < w d a.val ∨ (a = n ∧ j + (t.A d).rootMultiplicity (point q x h n) ≤ k)) by
    have eq : v 0 = fun i : Obs q => jets t.f (x^i.1.val) i.2 := by funext i; simp [v,point]
    have H := II197.cor63 (rows t x) v (transport t x hx)
      (t.deep x hx) _ nv t.A (point q x) (inj t.hq x hx) _ cover (fun d n => dest n d)
      (fun d n => w d n.val) this.1 this.2
    rw [eq] at H
    exact H
  constructor
  · intro d hd h n j le
    unfold rows
    dsimp only
    rw [hit _ _ _ _ _ _ d (ve d hd).1 _ (Nat.sub_le _ _)]
    apply mul_ne_zero
    · exact mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.sub_le _ _)).ne')
        (pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.mul_pos pq d.property.1).ne'))
    rw [Nat.sub_sub_self le]
    exact (leading _ _ (nz h n) (ve d hd).2.1 _ le_rfl).mpr rfl
  · intro d hd h n a j k ne
    obtain ⟨e,he,E,le,c⟩ := II222.support _ _ _ _ _ _ _ _ ne
    have eq : a.val*e.val = n.val*d.val := congrArg Subtype.val E
    have g := right_ne_zero_of_mul c
    have en : t.A e ≠ 0 := by
      intro z
      apply g
      rw [z]
      have ez (i : ℕ) : euler^[i] (0 : Polynomial K) = 0 := by
        induction i with
        | zero => rfl
        | succ i ih => rw [Function.iterate_succ_apply',ih];simp [euler]
      rw [ez,eval_zero]
    by_cases ed : e = d
    · subst e
      have an : a = n := Subtype.ext (Nat.eq_of_mul_eq_mul_right d.property.1 eq)
      subst a
      right
      refine ⟨rfl,?_⟩
      by_contra! hlt
      have ls : k-j < (t.A d).rootMultiplicity (point q x h n) := by omega
      exact ls.ne ((leading _ _ (nz h n) en _ ls.le).mp g)
    left
    unfold w
    rw [dif_pos hd]
    obtain ⟨add,lt⟩ := (ve d hd).2.2.choose_spec
    have v := congrArg (ve d hd).2.2.choose eq
    rw [add _ _ a.property.1 e.property.1,add _ _ n.property.1 d.property.1] at v
    linarith [lt e he en ed]
theorem nonempty (h : ∃ d ∈ t.S, t.A d ≠ 0) : (vertices t).Nonempty := by
  obtain ⟨d,hd,m⟩ := Finset.exists_max_image (t.S.filter (fun d => t.A d ≠ 0))
    Subtype.val (by obtain ⟨e,he,ne⟩ := h;exact ⟨e,mem_filter.mpr ⟨he,ne⟩⟩)
  obtain ⟨mem,nz⟩ := mem_filter.mp hd
  refine ⟨d,mem_filter.mpr ⟨mem,mem,nz,fun k => Real.log k,?_,?_⟩⟩
  · intro a b ha hb
    dsimp only
    rw [Nat.cast_mul,Real.log_mul (by positivity) (by positivity)]
  intro e he ne diff
  apply Real.log_lt_log (by exact_mod_cast e.property.1)
  exact_mod_cast lt_of_le_of_ne (m e (mem_filter.mpr ⟨he,ne⟩)) (fun eq => diff (Subtype.ext eq))

theorem safe (hx : disk x) (d : Lab q) (hd : vertex t d)
    (clean : ∀ y : K, disk y → (t.A d).eval y ≠ 0) :
    AlgebraicIndependent K (fun i : Obs q => jets t.f (x^i.1.val) i.2) := by
  have mem : d ∈ vertices t := mem_filter.mpr ⟨hd.1,hd⟩
  have nv : (vertices t).Nonempty := ⟨d,mem⟩
  let cost := fun h e => ∑ n ∈ sites t x hx e h, (t.A e).rootMultiplicity (point q x h n)
  have Z (h) : (vertices t).inf' nv (cost h) = 0 := by
    apply Nat.eq_zero_of_le_zero
    apply (Finset.inf'_le _ mem).trans
    apply le_of_eq
    apply sum_eq_zero
    intro n _
    apply rootMultiplicity_eq_zero
    exact clean _ (power hx _ (Nat.mul_pos (pow_pos (lt_of_lt_of_le (by decide) t.hq) h) n.property.1))
  obtain ⟨T,small,ai⟩ := (loss t x hx nv).2.1
  change #(↥(Tᶜ : Set (Obs q))) ≤ ↑(sSup (Set.range fun N : ℕ => ∑ h ∈ range N, (vertices t).inf' nv (cost h))) at small
  simp [Z] at small
  have em : IsEmpty (↥(Tᶜ : Set (Obs q))) := Cardinal.mk_eq_zero_iff.mp small
  have et : T = Set.univ := Set.eq_univ_of_forall (fun i => by by_contra h; exact em.false ⟨i,h⟩)
  subst T
  exact ai.comp (fun i => ⟨i,Set.mem_univ _⟩) (fun _ _ h => congrArg Subtype.val h)
end II226
