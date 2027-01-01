import CandidateII.Mixed.ConstGeneric
import CandidateII.Mixed.JointTools
import Core.Return169

/-!
# Joint genericity of all reduced Witt coordinates (Article II, Lemma `mixed:gluing`)

`joint_generic_of_scalar`: from the independence of the scalar coordinates of the product system to
the independence of all coordinates, including the argument and parameter derivatives of the variable
blocks. The locus of the joint tuple is invariant under the kernels of the iterates in the variable
direction (Lemma `norm:translate`, stable `II162.filtered`, for the joint coordinate ring), these are
dense in the variable group (stable `II169.firstDense`, `II169.subgroupDense`), and the constant
coordinates are independent.
-/

set_option autoImplicit false

noncomputable section
namespace CandidateII.Mixed

open II105 II106 II108 II150 II151 II153 II155 II156 II161 II164 II166 II154 II159 II162 II157
open II168 II169 Finset MvPolynomial
open scoped Classical

variable {K L : Type} [Field K] [CharZero K] [NormedField L]
    {l q m M J : ℕ} [hp : Fact l.Prime] [NormedAlgebra ℚ_[l] L]
    {j : K →+* L} {I : Type} {G : I → Type} {N : I → Set (K × K)}
    {t : Data l q I G} {u : Fin m → Index q G N}
variable {T : Tags N G} {d : Pair l j T J} {𝕜 : Type} [Field 𝕜] [Algebra (ZMod l) 𝕜]
variable (g : Grid t j u M J) (a : Model t d) (gp : g.par = a.par)
    (r : LocalRows 𝕜 g.columns.dim) (rep : Represents g a gp r)
variable {M' : Type} {r' : ℕ} (w : Setup 𝕜 q) (S : ConstWeights l 𝕜 M' r')
  (ut : M' → WittVector l (O 𝕜))

/-- The coordinate ring of the joint system. -/
abbrev JA (g : Grid t j u M J) (𝕜 : Type) [Field 𝕜] (M' : Type) (r' : ℕ) :=
  MvPolynomial (Fin g.columns.dim ⊕ CKey M' r') (O 𝕜)

/-- The untwisted coordinates of the constant map. -/
def cpoly (k : CKey M' r') : MvPolynomial (CKey M' r') (O 𝕜) :=
  (WittVector.map (MvPolynomial.C.comp w.σ.symm.toRingHom) (cvec ut k.1) +
    Lop S (MvPolynomial.C.comp w.world.c) (fun i => WittVector.mk l fun n => X (i, n)) k.1).coeff k.2

/-- The untwisted pullback of the joint map. -/
def pullJ : JA g 𝕜 M' r' →+* JA g 𝕜 M' r' :=
  eval₂Hom (MvPolynomial.C.comp w.σ.symm.toRingHom) (Sum.elim
    (fun k => rename Sum.inl (pull r w (X k))) (fun k => rename Sum.inr (cpoly w S ut k)))

omit [Algebra (ZMod l) 𝕜] in
theorem cpoly_eval (X' : M' × Fin r' → WittVector l (E 𝕜))
    (eq : ∀ i, X' i = WittVector.map (inc 𝕜) (cvec ut i) +
      WittVector.map w.a.τ.toRingHom (Lop S ((inc 𝕜).comp w.world.c) X' i)) (k : CKey M' r') :
    w.a.τ (eval₂Hom (inc 𝕜) (fun k : CKey M' r' => (X' k.1).coeff k.2) (cpoly w S ut k)) =
      (X' k.1).coeff k.2 := by
  let ev : MvPolynomial (CKey M' r') (O 𝕜) →+* E 𝕜 :=
    eval₂Hom (inc 𝕜) (fun k : CKey M' r' => (X' k.1).coeff k.2)
  have e1 : (ev.comp (MvPolynomial.C.comp w.σ.symm.toRingHom)) = (inc 𝕜).comp w.σ.symm.toRingHom := by
    ext c
    simp [ev]
  have e2 : (ev.comp (MvPolynomial.C.comp w.world.c)) = (inc 𝕜).comp w.world.c := by
    ext c
    simp [ev]
  have e3 : (fun i => WittVector.map ev (WittVector.mk l fun n => (X (i, n) :
      MvPolynomial (CKey M' r') (O 𝕜)))) = X' := by
    funext i
    ext n
    rw [WittVector.map_coeff, WittVector.coeff_mk]
    simp [ev]
  have h : ev (cpoly w S ut k) = (WittVector.map ((inc 𝕜).comp w.σ.symm.toRingHom) (cvec ut k.1) +
      Lop S ((inc 𝕜).comp w.world.c) X' k.1).coeff k.2 := by
    rw [cpoly, ← WittVector.map_coeff, map_add, map_map_witt, Lop_map, e1, e2, e3]
  change w.a.τ (ev _) = _
  rw [h]
  conv_rhs => rw [eq k.1]
  change w.a.τ.toRingHom _ = _
  have e4 : w.a.τ.toRingHom.comp ((inc 𝕜).comp w.σ.symm.toRingHom) = inc 𝕜 := by
    refine RingHom.ext fun c => ?_
    change w.a.τ (inc 𝕜 (w.σ.symm c)) = inc 𝕜 c
    rw [← w.comm, w.σ.apply_symm_apply]
  rw [← WittVector.map_coeff, map_add, map_map_witt, e4]

omit [Algebra (ZMod l) 𝕜] [CharZero K] in
theorem pullJ_eval (X' : M' × Fin r' → WittVector l (E 𝕜))
    (eq : ∀ i, X' i = WittVector.map (inc 𝕜) (cvec ut i) +
      WittVector.map w.a.τ.toRingHom (Lop S ((inc 𝕜).comp w.world.c) X' i))
    (x : Fin g.columns.dim → E 𝕜) (P : JA g 𝕜 M' r') :
    w.a.τ (eval₂Hom (inc 𝕜) (Sum.elim x (fun k : CKey M' r' => (X' k.1).coeff k.2))
      (pullJ g r w S ut P)) =
      eval₂Hom (inc 𝕜) (Sum.elim (act (II155.rf 𝕜) r (w.a.τ ∘ x))
        (fun k : CKey M' r' => (X' k.1).coeff k.2)) P := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    simp only [pullJ, eval₂Hom_C, RingHom.comp_apply]
    change w.a.τ (inc 𝕜 (w.σ.symm c)) = _
    rw [← w.comm, w.σ.apply_symm_apply]
  | add P Q hP hQ => simp only [map_add, hP, hQ]
  | mul_X P k ih =>
    rw [map_mul, map_mul, map_mul, ih, map_mul]
    congr 1
    rw [pullJ, eval₂Hom_X', eval₂Hom_X']
    rcases k with k | k
    · rw [Sum.elim_inl, Sum.elim_inl, eval₂Hom_rename, Sum.elim_comp_inl, pullEval g r w, eval₂Hom_X']
    · rw [Sum.elim_inr, Sum.elim_inr, eval₂Hom_rename, Sum.elim_comp_inr]
      exact cpoly_eval w S ut X' eq k

/-- The scalar part of the joint coordinate ring. -/
def baseJ (g : Grid t j u M J) (𝕜 : Type) [Field 𝕜] (M' : Type) (r' : ℕ) : Subring (JA g 𝕜 M' r') :=
  (rename (R := O 𝕜) (Sum.map (fun k : II150.Scalar g.columns => k.val) id :
    II150.Scalar g.columns ⊕ CKey M' r' → Fin g.columns.dim ⊕ CKey M' r')).toRingHom.range

omit [CharZero K] [Algebra (ZMod l) 𝕜] in
theorem baseJ_C (c : O 𝕜) : MvPolynomial.C c ∈ baseJ g 𝕜 M' r' := ⟨MvPolynomial.C c, by simp⟩

omit [CharZero K] [Algebra (ZMod l) 𝕜] in
theorem baseJ_left {P : MvPolynomial (Fin g.columns.dim) (O 𝕜)} (h : P ∈ baseRing g.columns (O 𝕜)) :
    rename Sum.inl P ∈ baseJ g 𝕜 M' r' := by
  obtain ⟨Q, rfl⟩ := h
  refine ⟨rename Sum.inl Q, ?_⟩
  change rename _ (rename _ Q) = rename _ (rename _ Q)
  rw [rename_rename, rename_rename]
  rfl

omit [CharZero K] [Algebra (ZMod l) 𝕜] in
theorem baseJ_right (P : MvPolynomial (CKey M' r') (O 𝕜)) :
    rename Sum.inr P ∈ baseJ g 𝕜 M' r' := by
  refine ⟨rename Sum.inr P, ?_⟩
  change rename _ (rename _ P) = _
  rw [rename_rename]
  rfl

omit [CharZero K] [Algebra (ZMod l) 𝕜] in
theorem baseJ_gen (P : JA g 𝕜 M' r') : P ∈ baseJ g 𝕜 M' r' ⊔ Subring.closure
    (Set.range (fun k : Der g.columns => (X (Sum.inl k.val) : JA g 𝕜 M' r'))) := by
  have le : baseJ g 𝕜 M' r' ≤ baseJ g 𝕜 M' r' ⊔ Subring.closure
    (Set.range (fun k : Der g.columns => (X (Sum.inl k.val) : JA g 𝕜 M' r'))) := le_sup_left
  induction P using MvPolynomial.induction_on with
  | C x => exact le (baseJ_C g x)
  | add p q hp hq => exact Subring.add_mem _ hp hq
  | mul_X p k ih =>
    apply Subring.mul_mem _ ih
    rcases k with k | k
    · by_cases h : g.columns.order (g.columns.index k).1 = 0
      · have := baseJ_left (M' := M') (r' := r') g (x_mem g.columns (O 𝕜) k h)
        rw [rename_X] at this
        exact le this
      · apply (show Subring.closure (Set.range (fun k : Der g.columns =>
          (X (Sum.inl k.val) : JA g 𝕜 M' r'))) ≤ _ from le_sup_right)
        exact Subring.subset_closure ⟨⟨k, h⟩, rfl⟩
    · have := baseJ_right (𝕜 := 𝕜) g (X k)
      rw [rename_X] at this
      exact le this

include rep in
theorem baseJ_stable (P : JA g 𝕜 M' r') (h : P ∈ baseJ g 𝕜 M' r') :
    pullJ g r w S ut P ∈ baseJ g 𝕜 M' r' := by
  obtain ⟨Q, rfl⟩ := h
  change pullJ g r w S ut (rename _ Q) ∈ _
  induction Q using MvPolynomial.induction_on with
  | C c =>
    rw [rename_C, pullJ, eval₂Hom_C]
    exact baseJ_C g _
  | add P Q hP hQ =>
    rw [map_add, map_add]
    exact Subring.add_mem _ hP hQ
  | mul_X P k hP =>
    rw [map_mul, map_mul]
    apply Subring.mul_mem _ hP
    rw [rename_X, pullJ, eval₂Hom_X']
    rcases k with k | k
    · exact baseJ_left g (II162.stable g a gp r rep w _ (x_mem g.columns (O 𝕜) k.val k.property))
    · exact baseJ_right g _

variable [CharP 𝕜 l]

include rep in
/-- The affine rows of the derivative coordinates of a variable rectangle (from the proof of the
stable `II162.transfer`). -/
theorem affine_rows (cop : Nat.Coprime q l) (test : tests 𝕜 t) (W : Fin g.columns.dim → ℕ)
    (hW : ∀ i k, II161.lower g.columns (g.columns.index i).1 (g.columns.index i).2.val k → W k < W i)
    (k : Der g.columns) : ∃ (c : O 𝕜) (v : MvPolynomial (Fin g.columns.dim) (O 𝕜)), c ≠ 0 ∧
      v ∈ baseRing g.columns (O 𝕜) ⊔ Subring.closure
        ((fun k : Der g.columns => (X k.val : MvPolynomial (Fin g.columns.dim) (O 𝕜))) ''
          {b | W b.val < W k.val}) ∧
      pull r w (X k.val) = MvPolynomial.C c * X k.val + v := by
  obtain ⟨u, hu, E⟩ := linear g a gp r rep cop test k.val k.property
  let f := w.σ.symm.toRingHom.comp (II155.i 𝕜)
  let ok := II161.lower g.columns (g.columns.index k.val).1 (g.columns.index k.val).2.val
  let Y : Der g.columns → MvPolynomial (Fin g.columns.dim) (O 𝕜) := fun k => X k.val
  let V := baseRing g.columns (O 𝕜) ⊔ Subring.closure (Y '' {b | W b.val < W k.val})
  have sub : baseRing g.columns (O 𝕜) ≤ V := le_sup_left
  refine ⟨f u, MvPolynomial.map f (aeval (R := RatFunc 𝕜)
      (keep g.columns (g.columns.index k.val).1 (g.columns.index k.val).2.val 𝕜)
        (r.coords k.val)), (map_ne_zero _).mpr hu, ?_, ?_⟩
  · apply II162.masked w _ ok V (fun y => sub (c_mem _ _ _))
    intro b hb
    by_cases h : g.columns.order (g.columns.index b).1 = 0
    · exact sub (x_mem _ _ _ h)
    apply (show Subring.closure (Y '' {b | W b.val < W k.val}) ≤ V from le_sup_right)
    exact Subring.subset_closure ⟨⟨b, h⟩, hW k.val b hb, rfl⟩
  · unfold pull
    rw [eval₂Hom_X']
    conv_lhs => rw [E, map_add, map_mul, map_C, map_X]

variable (X' : M' × Fin r' → WittVector l (E 𝕜))

/-- The joint point with variable part `x`. -/
abbrev JP (x : Fin g.columns.dim → E 𝕜) : Fin g.columns.dim ⊕ CKey M' r' → E 𝕜 :=
  Sum.elim x (fun k => (X' k.1).coeff k.2)

include rep in
/-- One step of Lemma `norm:translate` for the joint system. -/
theorem transferJ (co : Coherent w.a.pos a) (cop : Nat.Coprime q l) (test : tests 𝕜 t)
    (eq : ∀ i, X' i = WittVector.map (inc 𝕜) (cvec ut i) +
      WittVector.map w.a.τ.toRingHom (Lop S ((inc 𝕜).comp w.world.c) X' i))
    (gen : Function.Injective (eval₂Hom (inc 𝕜)
      (Sum.elim (fun k : II150.Scalar g.columns => point g.columns w.world k.val)
        (fun k : CKey M' r' => (X' k.1).coeff k.2))))
    (x : Fin g.columns.dim → E 𝕜)
    (dest : ∀ P : JA g 𝕜 M' r',
      eval₂Hom (inc 𝕜) (JP g X' (act (II155.rf 𝕜) r (w.a.τ ∘ x))) P = 0 ↔
      eval₂Hom (inc 𝕜) (JP g X' (point g.columns w.world)) P = 0) :
    ∀ P : JA g 𝕜 M' r', eval₂Hom (inc 𝕜) (JP g X' (point g.columns w.world)) P = 0 →
      eval₂Hom (inc 𝕜) (JP g X' x) P = 0 := by
  obtain ⟨W, hW⟩ := weights g.columns
  let Y : Der g.columns → JA g 𝕜 M' r' := fun k => X (Sum.inl k.val)
  refine filtered (baseJ g 𝕜 M' r') Y (fun k => W k.val) (pullJ g r w S ut) _ _ (baseJ_gen g)
    (baseJ_stable g a gp r rep w S ut) ?_ ?_ ?_ ?_
  · rintro _ ⟨Q, rfl⟩ hQ
    have hQ' : eval₂Hom (inc 𝕜) (JP g X' (point g.columns w.world)) (rename _ Q) = 0 := hQ
    rw [eval₂Hom_rename] at hQ'
    have e : (JP g X' (point g.columns w.world) ∘ Sum.map (fun k : II150.Scalar g.columns => k.val) id) =
        Sum.elim (fun k : II150.Scalar g.columns => point g.columns w.world k.val)
          (fun k : CKey M' r' => (X' k.1).coeff k.2) := by
      funext k
      rcases k with k | k <;> rfl
    rw [e] at hQ'
    rw [gen (hQ'.trans (map_zero _).symm), map_zero, map_zero]
  · intro P z
    apply w.a.τ.injective
    rw [map_zero, pullJ_eval g r w S ut X' eq, II162.fixed g a gp r rep w co]
    exact z
  · intro P
    rw [← map_eq_zero_iff w.a.τ w.a.τ.injective, pullJ_eval g r w S ut X' eq]
    exact dest P
  intro k
  obtain ⟨c, v, hc, hv, e⟩ := affine_rows g a gp r rep w cop test W hW k
  refine ⟨MvPolynomial.C c, rename Sum.inl v, baseJ_C g c, ?_, ?_, ?_⟩
  · rw [eval₂Hom_C]
    exact (map_ne_zero _).mpr hc
  · have le : baseRing g.columns (O 𝕜) ⊔ Subring.closure
        ((fun k : Der g.columns => (X k.val : MvPolynomial (Fin g.columns.dim) (O 𝕜))) ''
          {b | W b.val < W k.val}) ≤
        (baseJ g 𝕜 M' r' ⊔ Subring.closure (Y '' {b | W b.val < W k.val})).comap
          (rename (R := O 𝕜) (Sum.inl : _ → Fin g.columns.dim ⊕ CKey M' r')).toRingHom := by
      refine sup_le (fun P hP => ?_) (Subring.closure_le.mpr ?_)
      · exact (show baseJ g 𝕜 M' r' ≤ _ from le_sup_left) (baseJ_left g hP)
      · rintro _ ⟨b, hb, rfl⟩
        apply (show Subring.closure (Y '' {b | W b.val < W k.val}) ≤ _ from le_sup_right)
        exact Subring.subset_closure ⟨b, hb, (rename_X _ _).symm⟩
    exact le hv
  · change pullJ g r w S ut (X (Sum.inl k.val)) = _
    rw [pullJ, eval₂Hom_X', Sum.elim_inl, e, map_add, map_mul, rename_C, rename_X]

variable [CharP (O 𝕜) l]

omit [CharP (O 𝕜) l] in
set_option maxHeartbeats 1000000 in
include rep in
/-- Lemma `norm:translate` for the joint system in the variable direction. -/
theorem translateJ (co : Coherent w.a.pos a) (cop : Nat.Coprime q l) (test : tests 𝕜 t)
    (eq : ∀ i, X' i = WittVector.map (inc 𝕜) (cvec ut i) +
      WittVector.map w.a.τ.toRingHom (Lop S ((inc 𝕜).comp w.world.c) X' i))
    (gen : Function.Injective (eval₂Hom (inc 𝕜)
      (Sum.elim (fun k : II150.Scalar g.columns => point g.columns w.world k.val)
        (fun k : CKey M' r' => (X' k.1).coeff k.2))))
    (n : ℕ) (x : GW g.columns (O 𝕜)) (hx : x ∈ II168.level (hom g a gp r rep w) n)
    (P : JA g 𝕜 M' r') :
    eval₂Hom (inc 𝕜) (JP g X' (II169.shifted g w x)) P = 0 ↔
      eval₂Hom (inc 𝕜) (JP g X' (point g.columns w.world)) P = 0 := by
  have s0 : II169.shifted g w (0 : GW g.columns (O 𝕜)) = point g.columns w.world := by
    apply Function.LeftInverse.injective (dec_enc g.columns)
    have h : w.world.inc ∘ dec g.columns (0 : GW g.columns (O 𝕜)) = 0 := by
      ext
      simp [dec_zero]
    rw [II169.shifted, h, enc_add, enc_zero, add_zero]
  induction n generalizing x P with
  | zero =>
    have : x = 0 := hx
    rw [this, s0]
  | succ n ih =>
    have fwd : ∀ y ∈ II168.level (hom g a gp r rep w) (n + 1), ∀ P : JA g 𝕜 M' r',
        eval₂Hom (inc 𝕜) (JP g X' (point g.columns w.world)) P = 0 →
          eval₂Hom (inc 𝕜) (JP g X' (II169.shifted g w y)) P = 0 := by
      intro y hy
      apply transferJ g a gp r rep w S ut X' co cop test eq gen
      intro Q
      have acteq : act (II155.rf 𝕜) r (w.a.τ ∘ II169.shifted g w y) =
          II169.shifted g w (hom g a gp r rep w y) := by
        rw [show hom g a gp r rep w y = enc g.columns (II164.advance g.columns r w (dec g.columns y)) from
          rfl]
        unfold II169.shifted
        rw [dec_enc]
        exact translateAct g a gp r rep w co _
      rw [acteq]
      refine ih _ ?_ Q
      change (hom g a gp r rep w)^[n] (hom g a gp r rep w y) = 0
      rw [← Function.iterate_succ_apply]
      exact hy
    refine ⟨fun h => ?_, fwd x hx P⟩
    -- the translate of `P`
    let Tx : JA g 𝕜 M' r' →+* JA g 𝕜 M' r' := eval₂Hom MvPolynomial.C (Sum.elim
      (fun k => rename Sum.inl (II162.trans g.columns (dec g.columns x) (X k))) (fun k => X (Sum.inr k)))
    have hT : ∀ (y : Fin g.columns.dim → E 𝕜) (Q : JA g 𝕜 M' r'),
        eval₂Hom (inc 𝕜) (JP g X' y) (Tx Q) =
          eval₂Hom (inc 𝕜) (JP g X' (plus g.columns y (inc 𝕜 ∘ dec g.columns x))) Q := by
      intro y Q
      induction Q using MvPolynomial.induction_on with
      | C c => simp only [Tx, eval₂Hom_C]
      | add P Q hP hQ => simp only [map_add, hP, hQ]
      | mul_X P k ih =>
        rw [map_mul, map_mul, map_mul, ih]
        congr 1
        rw [eval₂Hom_X']
        rcases k with k | k
        · rw [Sum.elim_inl, eval₂Hom_rename, Sum.elim_comp_inl, eval_trans, eval₂Hom_X',
            eval₂Hom_X']
          rfl
        · rw [Sum.elim_inr, eval₂Hom_X', eval₂Hom_X']
          rfl
    have h1 : eval₂Hom (inc 𝕜) (JP g X' (point g.columns w.world)) (Tx P) = 0 := by
      rw [hT]
      exact h
    have h2 := fwd (-x) ((II168.level (hom g a gp r rep w) (n + 1)).neg_mem hx) (Tx P) h1
    have h3 : plus g.columns (II169.shifted g w (-x)) (inc 𝕜 ∘ dec g.columns x) =
        point g.columns w.world := by
      have := shifted_add g w (-x) x
      rw [neg_add_cancel, s0] at this
      exact this.symm
    rw [hT, h3] at h2
    exact h2

variable [IsAlgClosed 𝕜]

set_option maxHeartbeats 1000000 in
include rep in
/-- **From the scalar coordinates to all coordinates** (second paragraph of Lemma
`mixed:gluing`). -/
theorem joint_generic_of_scalar (loc : Local21 t w.world) (co : Coherent w.a.pos a)
    (cop : Nat.Coprime q l) (test : tests 𝕜 t)
    (eq : ∀ i, X' i = WittVector.map (inc 𝕜) (cvec ut i) +
      WittVector.map w.a.τ.toRingHom (Lop S ((inc 𝕜).comp w.world.c) X' i))
    (gen : Function.Injective (eval₂Hom (inc 𝕜)
      (Sum.elim (fun k : II150.Scalar g.columns => point g.columns w.world k.val)
        (fun k : CKey M' r' => (X' k.1).coeff k.2)))) :
    Function.Injective (eval₂Hom (inc 𝕜)
      (Sum.elim (point g.columns w.world) (fun k : CKey M' r' => (X' k.1).coeff k.2))) := by
  let F := hom g a gp r rep w
  let Hk : AddSubgroup (GW g.columns (O 𝕜)) :=
    { carrier := {x | ∃ n, x ∈ II168.level F n}
      zero_mem' := ⟨0, AddSubgroup.zero_mem _⟩
      add_mem' := by
        rintro x y ⟨n, hn⟩ ⟨n', hn'⟩
        exact ⟨max n n', AddSubgroup.add_mem _ (level_mono F (le_max_left _ _) hn)
          (level_mono F (le_max_right _ _) hn')⟩
      neg_mem' := by
        rintro x ⟨n, hn⟩
        exact ⟨n, AddSubgroup.neg_mem _ hn⟩ }
  have den : II150.dense (dec g.columns '' (Hk : Set (GW g.columns (O 𝕜)))) :=
    subgroupDense g.columns (fun i => (g.layout i).2.1) Hk fun P hP =>
      firstDense g a gp r rep w loc cop test P fun n x hx => hP x ⟨n, hx⟩
  have cgen : Function.Injective (eval₂Hom (inc 𝕜) (fun k : CKey M' r' => (X' k.1).coeff k.2)) :=
    inj_of_comp (inc 𝕜) Sum.inr Sum.inr_injective _ _ (fun _ => rfl) gen
  rw [injective_iff_map_eq_zero]
  intro P hP
  let cE : E 𝕜 →+* MvPolynomial (Fin g.columns.dim) (E 𝕜) := MvPolynomial.C
  -- `P` with the constant coordinates evaluated
  let Q : MvPolynomial (Fin g.columns.dim) (E 𝕜) :=
    eval₂Hom (cE.comp (inc 𝕜)) (Sum.elim X (fun k => cE ((X' k.1).coeff k.2))) P
  have evQ : ∀ y, eval y Q = eval₂Hom (inc 𝕜) (JP g X' y) P := by
    intro y
    unfold Q
    rw [map_eval₂Hom]
    have e1 : (eval y).comp (cE.comp (inc 𝕜)) = inc 𝕜 := by
      ext c
      simp [cE]
    rw [e1]
    congr 2
    funext k
    rcases k with k | k <;> simp [cE]
  let Q' : MvPolynomial (Fin g.columns.dim) (E 𝕜) :=
    eval₂Hom cE (plus g.columns (cE ∘ point g.columns w.world) X) Q
  have evQ' : ∀ y, eval y Q' = eval (plus g.columns (point g.columns w.world) y) Q := by
    intro y
    unfold Q'
    rw [map_eval₂Hom]
    have e1 : (eval y).comp cE = RingHom.id (E 𝕜) := by
      ext c
      simp [cE]
    rw [e1]
    have e2 : (fun i => eval y (plus g.columns (cE ∘ point g.columns w.world) X i)) =
        plus g.columns (point g.columns w.world) y := by
      funext i
      rw [II151.plusMap]
      congr 1
      · funext i
        simp [cE]
      · funext i
        simp
    rw [e2]
    rfl
  have Q0' : Q' = 0 := by
    apply denseChange (inc 𝕜) den
    rintro _ ⟨x, ⟨n, hn⟩, rfl⟩
    rw [evQ', evQ]
    exact (translateJ g a gp r rep w S ut X' co cop test eq gen n x hn P).mpr hP
  have Q0 : Q = 0 := by
    apply MvPolynomial.funext
    intro y
    obtain ⟨v, hv⟩ := plusOnto g.columns (point g.columns w.world) y
    rw [← hv, ← evQ', Q0', map_zero, map_zero]
  -- the coefficients in the constant coordinates
  let e := sumAlgEquiv (O 𝕜) (Fin g.columns.dim) (CKey M' r')
  have hQ : ∀ P : JA g 𝕜 M' r', eval₂Hom (cE.comp (inc 𝕜))
      (Sum.elim X (fun k => cE ((X' k.1).coeff k.2))) P =
      MvPolynomial.map (eval₂Hom (inc 𝕜) (fun k : CKey M' r' => (X' k.1).coeff k.2)) (e P) := by
    intro P
    induction P using MvPolynomial.induction_on with
    | C c => simp [e, sumAlgEquiv_C_inl, cE]
    | add P Q hP hQ => simp only [map_add, hP, hQ]
    | mul_X P k hP =>
      rw [map_mul, map_mul, map_mul, hP]
      congr 1
      rcases k with k | k <;> simp [e, sumAlgEquiv_X_inl, sumAlgEquiv_X_inr, cE]
  apply e.injective
  rw [map_zero]
  apply MvPolynomial.map_injective _ cgen
  rw [← hQ P, map_zero]
  exact Q0

end CandidateII.Mixed
