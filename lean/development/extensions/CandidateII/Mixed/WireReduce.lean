import Core.Initial168
import Core.Blocks166
import Core.Scalar166
import Core.Connect166

/-!
# A first scalar dependence at level zero (Article II, Lemma `mixed:reduction`)

A triangular scalar system over `Ω` on a finite set `K` of coordinates has rows
`A_i Y_i + B_i Y_i^ℓ + D_i Y_{par i}`, where `par i` is the predecessor of `i`
(or none) and has smaller rank. The level-zero rows of the variable blocks, of
the constant sites and of their product all have this form.

* `rows_dense`: property (c) of the scalar order: the points killed by an iterate of
  `y ↦ L(σ y)` are dense.
* `relation_of_dependence`: Lemma 5.9 at level zero for every such system. A dependence
  of a solution over `Ω` gives additive polynomials `R_i`, not all without linear
  term, with `Σ R_i(x_i) ∈ Ω` and `P(LY) = λ (σP)(Y) + μ (σP)(Y)^ℓ`, `λ ≠ 0`
  (this is `II168.Relation`). The stable `II168.reduce` is the case of chains with one
  weight per chain; the constant tower has one weight per position.
* `relation_axis`: the relation read on one variable.
-/

set_option autoImplicit false

noncomputable section
namespace CandidateII.Mixed

open MvPolynomial II168

section Rows
variable {K R : Type} [CommRing R]

/-- The rows of a triangular scalar system. -/
def rows (l : ℕ) (A B D : K → R) (par : K → Option K) (y : K → R) (i : K) : R :=
  A i * y i + B i * y i ^ l + D i * (par i).elim 0 y

end Rows

variable {K Ω E : Type} [Field Ω] [Field E] {l : ℕ} [hp : Fact l.Prime] [CharP Ω l]

theorem scalar_onto [IsAlgClosed Ω] (a b : Ω) (ha : a ≠ 0) (hb : b ≠ 0) (z : Ω) :
    ∃ x, a * x + b * x ^ l = z := by
  obtain ⟨S, hS, e⟩ := II164.linearized (l := l) a b ha hb z
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (hS.symm ▸ hp.out.pos : 0 < S.card)
  exact ⟨x, (e x).mp hx⟩

theorem rows_add (A B D : K → Ω) (par : K → Option K) (x y : K → Ω) :
    rows l A B D par (x + y) = rows l A B D par x + rows l A B D par y := by
  funext i
  simp only [rows, Pi.add_apply, add_pow_char]
  cases par i <;> simp <;> ring

/-- Property (c): density of the kernels of the iterates at level zero. -/
theorem rows_dense [Fintype K] [IsAlgClosed Ω] (σ : Ω ≃+* Ω) (A B D : K → Ω)
    (par : K → Option K) (rk : K → ℕ) (lt : ∀ i j, par i = some j → rk j < rk i)
    (ha : ∀ i, A i ≠ 0) (hb : ∀ i, B i ≠ 0) :
    II166.KDense (fun y => rows l A B D par (σ ∘ y)) := by
  let e : K × Fin 1 ≃ K := Equiv.prodUnique K (Fin 1)
  apply II166.reindex e
  let F : (K × Fin 1 → Ω) →+ (K × Fin 1 → Ω) :=
    AddMonoidHom.mk' (fun x => rows l A B D par (σ ∘ (x ∘ e.symm)) ∘ e) (by
      intro x y
      rw [show σ ∘ ((x + y) ∘ e.symm) = σ ∘ (x ∘ e.symm) + σ ∘ (y ∘ e.symm) by
        ext; simp, rows_add]
      rfl)
  let g : K → ((Fin 1 → Ω) →+ (Fin 1 → Ω)) := fun i =>
    II166.tower l σ (fun _ _ => A i) (fun _ _ => B i) 1
  refine II166.blocks F g rk ?_ ?_ ?_
  · intro i x low j
    obtain rfl : j = 0 := Subsingleton.elim _ _
    have hp0 : (par i).elim 0 (σ ∘ (x ∘ e.symm)) = 0 := by
      cases h : par i with
      | none => rfl
      | some k =>
        change σ (x (k, 0)) = 0
        rw [low k (lt i k h) 0, map_zero]
    change rows l A B D par (σ ∘ (x ∘ e.symm)) i =
      II166.chain l (fun _ _ => A i) (fun _ _ => B i) 1 (σ ∘ fun k => x (i, k)) 0
    rw [rows, hp0, mul_zero, add_zero, II166.chain, Fin.sum_univ_one]
    rfl
  · intro i y
    obtain ⟨z, hz⟩ := scalar_onto (l := l) (A i) (B i) (ha i) (hb i) (y 0)
    refine ⟨fun _ => σ.symm z, ?_⟩
    funext j
    obtain rfl : j = 0 := Subsingleton.elim _ _
    change II166.chain l (fun _ _ => A i) (fun _ _ => B i) 1 (σ ∘ fun _ => σ.symm z) 0 = _
    rw [II166.chain, Fin.sum_univ_one]
    simpa using hz
  · intro i
    exact II166.scalar σ (fun _ _ => A i) (fun _ _ => B i) (ha i) (hb i)

variable [IsAlgClosed Ω] [Fintype K] (ι : Ω →+* E) (σ : Ω ≃+* Ω)
    (τ : E ≃+* E) (comm : ∀ a, τ (ι a) = ι (σ a))

set_option maxHeartbeats 600000 in
include comm in
/-- **Lemma `mixed:reduction` at level zero**, for any triangular scalar system. -/
theorem relation_of_dependence (A B D : K → Ω) (par : K → Option K) (rk : K → ℕ)
    (lt : ∀ i j, par i = some j → rk j < rk i) (ha : ∀ i, A i ≠ 0) (hb : ∀ i, B i ≠ 0)
    (x : K → E) (u : K → Ω)
    (sol : ∀ i, ι (u i) + rows l (ι ∘ A) (ι ∘ B) (ι ∘ D) par (τ ∘ x) i = x i)
    (dep : ∃ P, P ≠ 0 ∧ eval₂Hom ι x P = 0) : Relation l ι σ x (rows l A B D par) := by
  classical
  let key : K → ℕ ×ₗ Fin (Fintype.card K) := fun i => toLex (rk i, Fintype.equivFin K i)
  have keyinj : Function.Injective key := fun i j h =>
    (Fintype.equivFin K).injective (congrArg (fun z => (ofLex z).2) h)
  let : LinearOrder K := LinearOrder.lift' key keyinj
  have lt' : ∀ i j, par i = some j → j < i := fun i j h => Prod.Lex.left _ _ (lt i j h)
  obtain ⟨z, hz, bad⟩ := first ι x dep
  have H (i : Seg z) : ∃ o : Option (Seg z),
      (∀ j, o = some j → initial z j < initial z i) ∧
      Option.map (initial z) o = par (initial z i) := by
    cases h : par (initial z i) with
    | none => exact ⟨none, by simp, rfl⟩
    | some k =>
      have hk := lt' _ _ h
      obtain ⟨j, hj⟩ := initial_mem (hk.le.trans (initial_le z i))
      exact ⟨some j, by intro v hv; cases hv; rwa [hj], by simp [hj]⟩
  choose p hp' he using H
  let e := initial z
  let e' : Seg z → K × Fin 1 := fun i => (e i, 0)
  let L := wire A B D e' p l
  have wr {F : Type} [Field F] (κ : Ω →+* F) (y : K → F) (i : Seg z) :
      eval₂Hom κ (y ∘ e) (L i) = rows l (κ ∘ A) (κ ∘ B) (κ ∘ D) par y (e i) := by
    have hE : (p i).elim 0 (y ∘ e) = (par (e i)).elim 0 y := by
      rw [← he]
      cases p i <;> rfl
    change eval₂Hom κ (y ∘ e) (wire A B D e' p l i) = _
    rw [wireEval, hE]
    rfl
  let : LinearOrder (Seg z) := LinearOrder.lift' e (initial_inj z)
  have link (y : K → Ω) : rows l A B D par y ∘ e = (fun i => eval (y ∘ e) (L i)) :=
    funext fun i => (wr (RingHom.id Ω) y i).symm
  have law := last (l := l) A B D e' p (fun i h =>
    (not_lt_of_ge (initial_le z i)) (hp' i none h))
  have add := wireAdd (l := l) A B D e' p
  have den := rows_dense (l := l) σ A B D par rk lt ha hb
  have de : II166.KDense (action σ L add) :=
    densityDown _ _ e (initial_inj z) (fun y => link (σ ∘ y)) den
  apply pad ι σ x _ (fun y i => eval y (L i)) e (initial_inj z) link
  refine depend ι σ τ comm L (u ∘ e) _ _ _ ?_ hz add law (ha _) (hb _) ?_
    (cap A B D e' p) ?_ ?_ bad
  · funext i
    exact (congrArg (fun y => ι (u (e i)) + y) (wr ι (τ ∘ x) i)).trans (sol (e i))
  · intro P van
    apply rename_injective some (Option.some_injective _)
    rw [map_zero]
    apply de
    rintro k ⟨m, _, h⟩
    rw [eval_rename]
    exact van m k h
  · intro i j h
    exact below A B D e' p i j h (fun eq => (not_lt_of_ge
      (show e i ≤ e j from le_of_lt h)) (hp' i j eq))
  · exact fun i => pivot A B D e' p i (ha _) (fun eq => (lt_irrefl _) (hp' i i eq))

omit [IsAlgClosed Ω] [CharP Ω l] in
/-- The relation of Lemma 5.9 read on the variable `i`: the rows that contain `Y_i` are
row `i` and the rows whose predecessor is `i`. -/
theorem relation_axis (A B D : K → Ω) (par : K → Option K)
    (self : ∀ i, par i ≠ some i)
    (R : K → Polynomial Ω) (add : ∀ i x y, (R i).eval (x + y) = (R i).eval x + (R i).eval y)
    (lam mu : Ω)
    (law : ∀ y, ∑ i, (R i).eval (rows l A B D par y i) =
      lam * (∑ i, ((R i).map σ.toRingHom).eval (y i)) +
      mu * (∑ i, ((R i).map σ.toRingHom).eval (y i)) ^ l)
    [DecidableEq K] (i : K) (t : Ω) :
    (R i).eval (A i * t + B i * t ^ l) +
      ∑ k ∈ Finset.univ.filter (fun k => par k = some i), (R k).eval (D k * t) =
    lam * ((R i).map σ.toRingHom).eval t + mu * ((R i).map σ.toRingHom).eval t ^ l := by
  have z0 : ∀ k, (R k).eval 0 = 0 := by
    intro k
    have := add k 0 0
    rw [add_zero] at this
    exact left_eq_add.mp this
  have z1 : ∀ k, ((R k).map σ.toRingHom).eval 0 = 0 := by
    intro k
    have h2 := Polynomial.hom_eval₂ (R k) (RingHom.id Ω) σ.toRingHom 0
    rw [RingHom.comp_id, map_zero] at h2
    rw [Polynomial.eval_map, ← h2]
    exact (congrArg σ (z0 k)).trans (map_zero σ)
  have h := law (Pi.single i t)
  have hs : ∑ k, ((R k).map σ.toRingHom).eval ((Pi.single i t : K → Ω) k) =
      ((R i).map σ.toRingHom).eval t := by
    rw [Finset.sum_eq_single i]
    · rw [Pi.single_eq_same]
    · intro k _ hk
      rw [Pi.single_eq_of_ne hk, z1]
    · intro h
      exact absurd (Finset.mem_univ i) h
  rw [hs] at h
  rw [← h, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  congr 1
  · rw [rows, Pi.single_eq_same]
    have : (par i).elim 0 (Pi.single i t : K → Ω) = 0 := by
      cases hpar : par i with
      | none => rfl
      | some k =>
        have : k ≠ i := fun e => self i (by rw [hpar, e])
        exact Pi.single_eq_of_ne this _
    rw [this, mul_zero, add_zero]
  · have hval : ∀ k ∈ Finset.univ.erase i, (R k).eval (rows l A B D par (Pi.single i t) k) =
        if par k = some i then (R k).eval (D k * t) else 0 := by
      intro k hk
      have hki : k ≠ i := (Finset.mem_erase.mp hk).1
      rw [rows, Pi.single_eq_of_ne hki, mul_zero, zero_pow hp.out.ne_zero, mul_zero, add_zero,
        zero_add]
      cases hpar : par k with
      | none => simp [z0]
      | some j =>
        by_cases hj : j = i
        · subst hj
          simp
        · simp [hj, z0]
    rw [Finset.sum_congr rfl hval, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
    exact ⟨fun h => ⟨fun e => self i (e ▸ h), h⟩, fun h => h.2⟩

end CandidateII.Mixed
