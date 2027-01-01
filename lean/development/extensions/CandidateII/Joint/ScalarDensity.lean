import CandidateII.Mixed.JointLevels
import CandidateII.Joint.LongGeneric

/-!
# Density over the scalar coordinates of level zero (Article II, properties (a)-(c) before Lemma 5.9)

The scalar coordinates of a variable rectangle are those of argument order zero, with all parameter
derivatives. The scalar columns are indexed by `II168.Plane g d` through `II168.anchor`.

* `plane_dense_zero`: the points killed by an iterate of the level-zero scalar operator
  `Y ↦ L(σ Y)` are dense. Only `a, b ≠ 0` is used.
* `plane_lift`: a preimage under the level-zero scalar operator lifts to all levels and orders.
* `plane_dense`: the kernels of the iterates on all levels have dense projection to the scalar
  coordinates of level zero.
* `scalar_raw_dense`, `scalar_total`: Lemma `norm:wittsub` for the scalar coordinates of the product
  of the variable group and the constant group.

None of (K1)-(K3) is used. The corresponding statements over all argument orders
(`II169.firstDense`, `CandidateII.Mixed.joint_dense`) need them. No external input.
-/

set_option autoImplicit false

noncomputable section
namespace CandidateII.Joint

open II105 II106 II108 II150 II151 II153 II155 II156 II161 II164 II166 II154 II159 II162 II157
open II168 II169 Finset MvPolynomial CandidateII.Mixed
open CandidateII.Joint.Long (NonzeroWeights)
open scoped Classical

theorem sigma_fin_ext {A : Type} {n : A → ℕ} {i i' : A} (h : i = i') (b : Fin (n i)) (b' : Fin (n i'))
    (e : b.val = b'.val) : (⟨i, b⟩ : Σ i, Fin (n i)) = ⟨i', b'⟩ := by
  subst h
  rw [Fin.ext e]

/-- A weight that is not zero modulo `ℓ` is not zero at any site. -/
theorem weightAt_ne {C Ω E : Type} [Field C] [Field Ω] [Field E] (w : World C Ω E) {m : ℕ}
    (hm : 0 < m) {P : Polynomial ℚ} (h : red C P ≠ 0) : weightAt w m P ≠ 0 := by
  intro e
  have h1 : (Polynomial.expand C m (red C P)).eval₂ w.c w.x = 0 := by
    rw [Polynomial.expand_eq_comp_X_pow, Polynomial.eval₂_comp, Polynomial.eval₂_X_pow]
    exact e
  exact h ((Polynomial.expand_eq_zero hm).mp (w.transcendental _ h1))

theorem lines_eq_rows {Ω J : Type} [Field Ω] (l : ℕ) (A B D : J → Ω) (n : ℕ) (y : J × Fin n → Ω)
    (i : J × Fin n) :
    II168.lines l A B D n y i =
      CandidateII.Mixed.rows l (fun i : J × Fin n => A i.1) (fun i => B i.1) (fun i => D i.1) cpar y i := by
  unfold II168.lines CandidateII.Mixed.rows cpar
  by_cases h : 0 < i.2.val
  · rw [dite_eq_left h, dite_eq_left h]
    rfl
  · rw [dite_eq_right h, dite_eq_right h, Option.elim_none, mul_zero]

variable {K L : Type} [Field K] [CharZero K] [NormedField L]
    {l q m M J : ℕ} [hp : Fact l.Prime] [NormedAlgebra ℚ_[l] L]
    {j : K →+* L} {I : Type} {G : I → Type} {N : I → Set (K × K)}
    {t : Data l q I G} {u : Fin m → Index q G N}
variable {T : Tags N G} {d : Pair l j T J} {𝕜 : Type} [Field 𝕜] [Algebra (ZMod l) 𝕜]
variable (g : Grid t j u M J) (a : Model t d) (gp : g.par = a.par)
    (r : LocalRows 𝕜 g.columns.dim) (rep : Represents g a gp r)
variable [CharP 𝕜 l] (w : Setup 𝕜 q)

/-- The level-zero rows of `L` in the scalar coordinates of the variable blocks:
`a Y_{β,k} + b Σ_v U_{β,v} Y_{v,k}^ℓ + d Y_{β,k-1}`. -/
def planeOp (y : Plane g d → O 𝕜) : Plane g d → O 𝕜 :=
  bundle l (Wt g w t.A) (Wt g w t.B) (Wt g w t.D) (mat d w) y

section Zero
variable [CharP (O 𝕜) l] [IsAlgClosed 𝕜]

omit [CharZero K] [Algebra (ZMod l) 𝕜] [CharP 𝕜 l] [CharP (O 𝕜) l] [IsAlgClosed 𝕜] in
theorem plane_weight_ne (test : NonzeroWeights 𝕜 t) (z : Root g) :
    Wt g w t.A z ≠ 0 ∧ Wt g w t.B z ≠ 0 :=
  ⟨weightAt_ne w.world (g.validSite z.1 z.2).1 (left_ne_zero_of_mul (test _)),
    weightAt_ne w.world (g.validSite z.1 z.2).1 (right_ne_zero_of_mul (test _))⟩

set_option maxHeartbeats 1000000 in
/-- Property (c) at level zero for the variable blocks. -/
theorem plane_dense_zero (test : NonzeroWeights 𝕜 t) :
    KDense (fun y : Plane g d → O 𝕜 => planeOp g w (w.σ ∘ y)) := by
  obtain ⟨η, -, inv, tw⟩ := II164.moore (l := l) d.P d.p d.p0 d.unit (redCoeffs l j 𝕜)
  have inv' : IsUnit (II168.basis d w η) := inv.map w.world.c.mapMatrix
  have tw' (i k) : ∑ v, II168.basis d w η i v * II168.mat d w v k =
      (II168.basis d w η i k) ^ l := by
    simpa only [II168.basis, II168.mat, II166.U, Matrix.of_apply, map_sum, map_mul, map_pow] using
      congrArg w.world.c (tw i k)
  let Q := II168.basis d w η
  have invQ : IsUnit Q.det := (Matrix.isUnit_iff_isUnit_det Q).mp inv'
  have den := rows_dense (l := l) w.σ (fun i : Plane g d => Wt g w t.A i.1.1)
    (fun i => Wt g w t.B i.1.1) (fun i => Wt g w t.D i.1.1) cpar (fun i => i.2.val)
    (fun i k h => by have := (cpar_some h).2; omega) (fun i => (plane_weight_ne g w test i.1.1).1)
    (fun i => (plane_weight_ne g w test i.1.1).2)
  refine mixDense Q⁻¹ ((Matrix.isUnit_iff_isUnit_det _).mpr (Matrix.isUnit_nonsing_inv_det Q invQ))
    _ _ ?_ den
  intro y
  have h1 : II168.mix Q (planeOp g w (w.σ ∘ II168.mix Q⁻¹ y)) =
      CandidateII.Mixed.rows l (fun i : Plane g d => Wt g w t.A i.1.1) (fun i => Wt g w t.B i.1.1)
        (fun i => Wt g w t.D i.1.1) cpar (w.σ ∘ y) := by
    unfold planeOp
    rw [twist _ _ _ _ _ tw', mixComm w.σ Q (fun _ _ => w.world.fix _),
      mixCancel (Matrix.mul_nonsing_inv Q invQ)]
    funext i
    exact lines_eq_rows l _ _ _ _ _ i
  rw [← h1, mixCancel (Matrix.nonsing_inv_mul Q invQ)]

omit [CharZero K] [Algebra (ZMod l) 𝕜] [CharP 𝕜 l] [CharP (O 𝕜) l] [IsAlgClosed 𝕜] in
/-- The level-zero part of `Y ↦ L(σ Y)`. -/
theorem project_advance (x : Key g → O 𝕜) : project g (advance g.columns r w x) =
    project g (act (II155.i 𝕜) r (w.world.σ ∘ x)) - project g (act (II155.i 𝕜) r 0) := by
  let s := g.columns
  have E : act (II155.i 𝕜) r (w.world.σ ∘ x) =
      plus s (advance s r w x) (act (II155.i 𝕜) r 0) := by
    funext k
    rw [← pack_coeff s (act (II155.i 𝕜) r (w.world.σ ∘ x)) k, ← pack_coeff s (plus s _ _) k,
      pack_add]
    congr 1
    change _ = pack s (coords s (vec s (phi w.world (r.sys 0) (w.world.σ ∘ x)) -
      vec s (phi w.world (r.sys 0) 0))) _ + _
    rw [phiAct, phiAct, pack, pack, truncCoords, Pi.sub_apply, map_sub, pack, sub_add_cancel]
  rw [E, project_plus, add_sub_cancel_right]

/-- The key of level zero in the scalar column `z`. -/
def planeKey (z : Plane g d) : Key g :=
  g.columns.index.symm ⟨anchor g a gp z, ⟨0, (g.layout _).2.1⟩⟩

/-- The scalar keys of level zero are the first keys of the order. -/
theorem planeKey_low (k : Key g)
    (hk : ht g.columns k ≤ univ.sup fun z : Plane g d => ht g.columns (planeKey g a gp z)) :
    ∃ z, planeKey g a gp z = k := by
  have ix (z : Plane g d) : g.columns.index (planeKey g a gp z) =
      ⟨anchor g a gp z, ⟨0, (g.layout _).2.1⟩⟩ := Equiv.apply_symm_apply _ _
  by_cases hs : lev g.columns k = 0 ∧ g.columns.order (col g.columns k) = 0
  · obtain ⟨z, hz⟩ := anchorCovers g a gp _ hs.2
    refine ⟨z, g.columns.index.injective ?_⟩
    rw [ix]
    exact sigma_fin_ext hz _ _ hs.1.symm
  · exfalso
    have lt (z : Plane g d) : ht g.columns (planeKey g a gp z) < ht g.columns k := by
      have low : lower g.columns (col g.columns k) (lev g.columns k) (planeKey g a gp z) := by
        have h1 : (g.columns.index (planeKey g a gp z)).2.val = 0 := by rw [ix]
        have h2 : g.columns.order (g.columns.index (planeKey g a gp z)).1 = 0 := by
          rw [ix]
          exact anchor_order g a gp z
        unfold lower
        simp only [h1, h2]
        rcases Nat.eq_zero_or_pos (lev g.columns k) with h0 | h0
        · exact Or.inr ⟨h0.symm, Or.inl (Nat.pos_of_ne_zero fun h => hs ⟨h0, h⟩)⟩
        · exact Or.inl h0
      exact lower_height g.columns _ _ _ low
    obtain ⟨p, hp⟩ := (slot g a gp).surjective (col g.columns k)
    have z0 : Plane g d := ((p.1.1, p.2.1), p.1.2)
    exact absurd hk (not_le.mpr ((Finset.sup_lt_iff ((Nat.zero_le _).trans_lt (lt z0))).mpr
      fun z _ => lt z))

include rep in
set_option maxHeartbeats 1000000 in
/-- A preimage under the level-zero scalar operator lifts to all levels and orders. -/
theorem plane_lift (cop : Nat.Coprime q l) (test : NonzeroWeights 𝕜 t)
    (x : Key g → O 𝕜) (y : Plane g d → O 𝕜)
    (h : planeOp g w (w.σ ∘ y) = project g x ∘ anchor g a gp) :
    ∃ z, project g z ∘ anchor g a gp = y ∧ advance g.columns r w z = x := by
  let y' : Fin g.columns.count → O 𝕜 := Function.extend (anchor g a gp) y 0
  have ey : y' ∘ anchor g a gp = y := funext fun z => (anchor_inj g a gp).extend_apply _ _ z
  obtain ⟨z', hz, hx⟩ := Long.II169.solve g a gp r rep w cop test
    (univ.sup fun z : Plane g d => ht g.columns (planeKey g a gp z)) (seed g y') x (by
      intro k hk
      obtain ⟨z, rfl⟩ := planeKey_low g a gp k hk
      have h1 : project g (advance g.columns r w (seed g y')) (anchor g a gp z) =
          project g x (anchor g a gp z) := by
        rw [project_advance]
        have h2 := congrFun (aligned g a gp r rep w y') z
        rw [ey] at h2
        exact h2.trans (congrFun h z)
      exact h1)
  refine ⟨z', funext fun z => ?_, hx⟩
  have h1 : z' (planeKey g a gp z) = seed g y' (planeKey g a gp z) :=
    hz _ (Finset.le_sup (f := fun z => ht g.columns (planeKey g a gp z)) (mem_univ z))
  have h2 : (g.columns.index (planeKey g a gp z)).1 = anchor g a gp z :=
    congrArg Sigma.fst (g.columns.index.apply_symm_apply _)
  have h3 : seed g y' (planeKey g a gp z) = y z := (congrArg y' h2).trans (congrFun ey z)
  exact h1.trans h3

/-- The scalar coordinates of level zero of a point of the variable group. -/
def planeProj : GW g.columns (O 𝕜) →+ (Plane g d → O 𝕜) :=
  AddMonoidHom.mk' (fun x => II169.first g.columns x ∘ anchor g a gp) (by
    intro x y
    rw [map_add]
    rfl)

set_option maxHeartbeats 1000000 in
/-- Property (c): the kernels of the iterates have dense scalar projection at level zero. -/
theorem plane_dense (cop : Nat.Coprime q l) (test : NonzeroWeights 𝕜 t)
    (P : MvPolynomial (Plane g d) (O 𝕜))
    (van : ∀ n, ∀ x ∈ II168.level (hom g a gp r rep w) n, eval (planeProj g a gp x) P = 0) :
    P = 0 := by
  apply plane_dense_zero g w test P
  rintro y ⟨n, -, hy⟩
  obtain ⟨z, hz, e⟩ := II164.liftKernel (advance g.columns r w)
    (fun y : Plane g d → O 𝕜 => planeOp g w (w.σ ∘ y)) (fun x => project g x ∘ anchor g a gp) rfl
    (plane_lift g a gp r rep w cop test) n y hy
  have sem : Function.Semiconj (enc g.columns) (advance g.columns r w) (hom g a gp r rep w) := by
    intro x
    change _ = enc g.columns (advance g.columns r w (dec g.columns (enc g.columns x)))
    rw [dec_enc]
  have H := van n (enc g.columns z) (by
    change (hom g a gp r rep w)^[n] (enc g.columns z) = 0
    rw [← sem.iterate_right n z, e, enc_zero])
  have eq : II169.first g.columns (enc g.columns z) = project g z := by
    funext i
    change (vec g.columns (dec g.columns (enc g.columns z)) i).coeff 0 = _
    rw [dec_enc]
    simp [project, vec, (g.layout i).2.1]
  have eq2 : planeProj g a gp (enc g.columns z) = y := by
    rw [← hz, ← eq]
    rfl
  rwa [eq2] at H

end Zero

section Raw
variable [IsAlgClosed 𝕜] [CharP (O 𝕜) l] {M' : Type} {r' : ℕ}

omit [CharZero K] [CharP 𝕜 l] [Algebra (ZMod l) 𝕜] [IsAlgClosed 𝕜] in
set_option maxHeartbeats 800000 in
/-- Lemma `norm:wittsub` for the scalar columns of a layout, listed by `c`, and the constant group. -/
theorem scalar_raw_dense (s : Columns l j G) (pos : ∀ i, 0 < s.len i) {A : Type} [Fintype A]
    (c : A → Fin s.count) (cinj : Function.Injective c) (ord : ∀ z, s.order (c z) = 0)
    (cov : ∀ i, s.order i = 0 → ∃ z, c z = i)
    (H : AddSubgroup (GW s (O 𝕜) × CG l 𝕜 M' r'))
    (hH : ∀ P : MvPolynomial (A ⊕ (M' × Fin r')) (O 𝕜),
      (∀ x ∈ H, eval (Sum.elim (II169.first s x.1 ∘ c) (cproj x.2)) P = 0) → P = 0)
    (P : MvPolynomial (II150.Scalar s ⊕ CKey M' r') (O 𝕜))
    (h : ∀ x ∈ H, eval (Sum.elim (fun k : II150.Scalar s => dec s x.1 k.val) (ofG x.2)) P = 0) :
    P = 0 := by
  let K1 : Finset (M' × Fin r') := P.vars.toRight.image Prod.fst
  let N := P.vars.toRight.sup Prod.snd + 1
  let n : A ⊕ K1 → ℕ := Sum.elim (fun z => s.len (c z)) fun _ => N
  have npos : ∀ i, 0 < n i := by
    rintro (i | i)
    · exact pos _
    · exact Nat.succ_pos _
  have ordk (z : A) (b : Fin (s.len (c z))) :
      s.order (s.index (s.index.symm ⟨c z, b⟩)).1 = 0 := by
    rw [Equiv.apply_symm_apply]
    exact ord z
  let e1 : (Σ i, Fin (n i)) → II150.Scalar s ⊕ CKey M' r' := fun z => match z with
    | ⟨Sum.inl i, b⟩ => Sum.inl ⟨s.index.symm ⟨c i, b⟩, ordk i b⟩
    | ⟨Sum.inr i, b⟩ => Sum.inr (i.val, b.val)
  have e1inj : Function.Injective e1 := by
    rintro ⟨i | i, b⟩ ⟨i' | i', b'⟩ hh
    · have h1 := s.index.symm.injective (congrArg Subtype.val (Sum.inl.inj hh))
      have h2 : i = i' := cinj (congrArg Sigma.fst h1)
      subst h2
      have h3 : b = b' := eq_of_heq (Sigma.mk.inj h1).2
      rw [h3]
    · exact absurd hh Sum.inl_ne_inr
    · exact absurd hh Sum.inr_ne_inl
    · have h1 := Sum.inr.inj hh
      have h2 : i = i' := Subtype.ext (congrArg Prod.fst h1)
      subst h2
      have h3 : b = b' := Fin.ext (congrArg Prod.snd h1)
      rw [h3]
  obtain ⟨Q, hPQ⟩ := exists_rename_eq_of_vars_subset_range P e1 e1inj (by
    rintro (k | ⟨i, b⟩) hv
    · obtain ⟨z, hz⟩ := cov _ k.property
      refine ⟨⟨Sum.inl z, Fin.cast (congrArg s.len hz.symm) (s.index k.val).2⟩,
        congrArg Sum.inl (Subtype.ext (s.index.injective ?_))⟩
      refine (s.index.apply_symm_apply _).trans ?_
      exact sigma_fin_ext hz _ _ rfl
    · have hv' := mem_toRight.mpr hv
      exact ⟨⟨Sum.inr ⟨i, mem_image.mpr ⟨(i, b), hv', rfl⟩⟩,
        ⟨b, Nat.lt_succ_of_le (Finset.le_sup (f := Prod.snd) hv')⟩⟩, rfl⟩)
  rw [← hPQ] at h ⊢
  let Φ : GW s (O 𝕜) × CG l 𝕜 M' r' →+ ∀ i, TruncatedWittVector l (n i) (O 𝕜) :=
    AddMonoidHom.mk' (fun x i => match i with
      | Sum.inl i => x.1 (c i)
      | Sum.inr i => WittVector.truncate N (x.2 i.val)) (by
        intro x y
        funext i
        rcases i with i | i
        · rfl
        · exact map_add (WittVector.truncate N) _ _)
  have hQ : Q = 0 := by
    refine witt_dense n npos (H.map Φ) ?_ Q ?_
    · intro R hR
      apply rename_injective (Sum.map id Subtype.val : A ⊕ K1 → A ⊕ (M' × Fin r'))
        (Function.injective_id.sumMap Subtype.val_injective)
      rw [map_zero]
      apply hH
      intro x hx
      rw [eval_rename, ← hR (Φ x) ⟨x, hx, rfl⟩]
      congr 2
      funext i
      rcases i with i | i
      · exact first_eq s pos x.1 (c i)
      · exact (WittVector.coeff_truncate (p := l) (x.2 i.val) ⟨0, Nat.succ_pos _⟩).symm
    · rintro _ ⟨x, hx, rfl⟩
      rw [← h x hx, eval_rename]
      congr 2
      funext z
      rcases z with ⟨i | i, b⟩
      · change _ = II107.coord x.1 (s.index (s.index.symm ⟨c i, b⟩))
        rw [Equiv.apply_symm_apply]
        rfl
      · exact WittVector.coeff_truncate (p := l) (x.2 i.val) b
  rw [hQ, map_zero]

end Raw

section Total

omit [CharZero K] in
theorem plus_column {R : Type} [CommRing R] (s : Columns l j G) (x y z : Fin s.dim → R)
    (k : Fin s.dim) (h : ∀ k', (s.index k').1 = (s.index k).1 → y k' = z k') :
    plus s x y k = plus s x z k := by
  have e : vec s y (s.index k).1 = vec s z (s.index k).1 := by
    ext n
    simp only [vec, WittVector.coeff_mk]
    split
    next hn =>
      have e := congrArg Sigma.fst (s.index.apply_symm_apply ⟨(s.index k).1, ⟨n, hn⟩⟩)
      exact h _ e
    next => rfl
  change (vec s x _ + vec s y _).coeff _ = (vec s x _ + vec s z _).coeff _
  rw [e]

/-- A scalar coordinate of a translate uses only the scalar coordinates of the translation. -/
theorem changeV_scalar {A : Type} [CommRing A] (B : ℕ → Mat d A) (p y z : Key g → A)
    (h : ∀ k, g.columns.order (col g.columns k) = 0 → y k = z k) (k : Key g)
    (hk : g.columns.order (col g.columns k) = 0) :
    changeV g a gp B (plus g.columns p y) k = changeV g a gp B (plus g.columns p z) k := by
  unfold changeV
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [plus_column g.columns p y z (move g a gp k v) fun k' e => h k'
    ((congrArg g.columns.order e).trans ((order_move g a gp k v).trans hk))]

theorem changeV_eval {Ω E Key' : Type} [Field Ω] [Field E] (ι : Ω →+* E) (B : ℕ → Mat d Ω)
    (p : Key g → E) (V : Key g → MvPolynomial Key' E) (y : Key' → E) (k : Key g) :
    eval y (changeV g a gp (fun n => (B n).map ((MvPolynomial.C : E →+* MvPolynomial Key' E).comp ι))
      (plus g.columns ((MvPolynomial.C : E →+* MvPolynomial Key' E) ∘ p) V) k) =
      changeV g a gp (fun n => (B n).map ι) (plus g.columns p (eval y ∘ V)) k := by
  rw [changeV_map]
  have e1 : (fun n => ((B n).map ((MvPolynomial.C : E →+* MvPolynomial Key' E).comp ι)).map (eval y)) =
      fun n => (B n).map ι := by
    funext n
    ext i v
    simp
  have e0 : eval y ∘ ((MvPolynomial.C : E →+* MvPolynomial Key' E) ∘ p) = p := by
    funext i
    simp
  have e2 : eval y ∘ plus g.columns ((MvPolynomial.C : E →+* MvPolynomial Key' E) ∘ p) V =
      plus g.columns p (eval y ∘ V) := by
    funext i
    rw [Function.comp_apply, II151.plusMap]
    exact congrArg (fun z => plus g.columns z (eval y ∘ V) i) e0
  rw [e1, e2]

variable [IsAlgClosed 𝕜] [CharP (O 𝕜) l] {M' : Type} {r' : ℕ} {w}

omit [CharP 𝕜 l] [IsAlgClosed 𝕜] in
set_option maxHeartbeats 1000000 in
/-- A polynomial in the scalar coordinates that vanishes on the translates of the joint tuple by a
subgroup with dense scalar projection at level zero is zero. -/
theorem scalar_total (f : II169.Frame d w) (X : M' × Fin r' → WittVector l (E 𝕜))
    (H : AddSubgroup (GW g.columns (O 𝕜) × CG l 𝕜 M' r'))
    (hH : ∀ P : MvPolynomial (Plane g d ⊕ (M' × Fin r')) (O 𝕜),
      (∀ x ∈ H, eval (sumPi (planeProj g a gp) cproj x) P = 0) → P = 0)
    (P : MvPolynomial (II150.Scalar g.columns ⊕ CKey M' r') (O 𝕜))
    (h : ∀ x ∈ H, eval₂Hom (inc 𝕜) (ZJ g a gp f X x) P = 0) : P = 0 := by
  let ι := inc 𝕜
  let Key' := II150.Scalar g.columns ⊕ CKey M' r'
  let cA : E 𝕜 →+* MvPolynomial Key' (E 𝕜) := MvPolynomial.C
  let V : Key g → MvPolynomial Key' (E 𝕜) := fun i =>
    if h : g.columns.order (col g.columns i) = 0 then MvPolynomial.X (Sum.inl ⟨i, h⟩) else 0
  let W : II150.Scalar g.columns ⊕ CKey M' r' → MvPolynomial Key' (E 𝕜) := Sum.elim
    (fun k => changeV g a gp (fun n => (f.B n).map (cA.comp ι))
      (plus g.columns (cA ∘ point g.columns w.world) V) k.val)
    (fun k => rename Sum.inr (univX X k))
  have W1 : ∀ (y : Key' → E 𝕜) (v : Key g → E 𝕜)
      (_ : ∀ k : II150.Scalar g.columns, y (Sum.inl k) = v k.val) (k : II150.Scalar g.columns),
      eval y (W (Sum.inl k)) = changeV g a gp (fun n => (f.B n).map ι)
        (plus g.columns (point g.columns w.world) v) k.val := by
    intro y v hv k
    refine (changeV_eval g a gp ι f.B (point g.columns w.world) V y k.val).trans ?_
    refine changeV_scalar g a gp _ _ _ _ (fun i hi => ?_) k.val k.property
    simp only [Function.comp_apply, V, dite_eq_left hi, eval_X]
    exact hv ⟨i, hi⟩
  have W2 : ∀ (y : Key' → E 𝕜) (k : CKey M' r'),
      eval y (W (Sum.inr k)) = eval (y ∘ Sum.inr) (univX X k) := by
    intro y k
    change eval y (rename Sum.inr (univX X k)) = _
    rw [eval_rename]
  refine total_of ι (H : Set _) (fun x : GW g.columns (O 𝕜) × CG l 𝕜 M' r' =>
      Sum.elim (fun k : II150.Scalar g.columns => dec g.columns x.1 k.val) (ofG x.2))
    (scalar_raw_dense g.columns (fun i => (g.layout i).2.1) (anchor g a gp) (anchor_inj g a gp)
      (anchor_order g a gp) (anchorCovers g a gp) H (fun P hP => hH P hP)) W (ZJ g a gp f X)
    ?_ ?_ P h
  · rintro x - (k | k)
    · exact W1 _ (ι ∘ dec g.columns x.1) (fun _ => rfl) k
    · rw [W2, univX_eval]
      change _ = Zc X x.2 k
      rw [Zc]
      congr 2
  · intro z
    let y0 : Key g → E 𝕜 := fun k => if hk : g.columns.order (g.columns.index k).1 = 0 then
      ι (z (Sum.inl ⟨k, hk⟩)) else 0
    let D (n) := (f.D n).map ι
    obtain ⟨v, hv⟩ := plusOnto g.columns (point g.columns w.world) (changeV g a gp D y0)
    have inv (n) : (f.B n).map ι * D n = 1 := by
      have hh := congrArg ι.mapMatrix (f.inv n)
      rw [map_mul, map_one] at hh
      exact hh
    let zW : M' × Fin r' → WittVector l (E 𝕜) := fun i =>
      WittVector.mk l fun n => ι (z (Sum.inr (i, n)))
    refine ⟨Sum.elim (fun k => v k.val) (fun k => (zW k.1 - X k.1).coeff k.2), ?_⟩
    rintro (k | k)
    · rw [W1 _ v (fun _ => rfl), hv, II169.inverse g a gp _ _ inv]
      exact dite_eq_left k.property
    · rw [W2, Sum.elim_comp_inr, univX_eval,
        show (WittVector.mk l fun n => (zW k.1 - X k.1).coeff n) = zW k.1 - X k.1 from rfl,
        add_sub_cancel]
      exact congrFun (WittVector.coeff_mk _ _) _

end Total

end CandidateII.Joint
