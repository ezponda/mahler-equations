import CandidateII.Mixed.ConstGeneric

/-!
# Lemma `mixed:diffgen` on all Witt levels: density, pure translations and conclusion

`const_dense`: property (c) of the scalar order on all levels (level zero is `rows_dense`,
the lift is triangular). `const_band`: pure translations in one coordinate lift through the
operator. `const_raw_dense`, `const_total`: a subgroup dense at level zero has no common zero
relation on its translates of the tuple. `const_witt_generic`: Lemma 5.10.
-/

set_option autoImplicit false

noncomputable section
namespace CandidateII.Mixed

open WittVector II155

variable {𝕜 : Type} [Field 𝕜] [IsAlgClosed 𝕜] {l q : ℕ} [hp : Fact l.Prime] [CharP 𝕜 l]
  [CharP (O 𝕜) l] {M : Type} {r : ℕ} (w : Setup 𝕜 q) (S : ConstWeights l 𝕜 M r)

/-- The rows of level zero, `y ↦ L_0(σ y)`. -/
def F0 (y : M × Fin r → O 𝕜) : M × Fin r → O 𝕜 :=
  rows l (fun i => w.world.c ((S.a i.2).coeff 0)) (fun i => w.world.c ((S.b i.2).coeff 0))
    (fun _ => 1) cpar (w.σ ∘ y)

omit [IsAlgClosed 𝕜] [CharP 𝕜 l] in
theorem cproj_Fc (g : CG l 𝕜 M r) : cproj (Fc w S g) = F0 w S (cproj g) := by
  funext i
  have h0 : cproj (Fc w S g) i =
    (Lop S w.world.c (fun k => WittVector.map w.σ.toRingHom (g k)) i).coeff 0 := rfl
  rw [h0]
  have e : ((cpar i).elim 0 fun k => WittVector.map w.σ.toRingHom (g k)).coeff 0 =
      (cpar i).elim 0 (w.σ ∘ cproj g) := by
    cases cpar i with
    | none => exact zero_coeff _ _ _
    | some k => exact map_coeff _ _ _
  rw [Lop, add_coeff_zero, add_coeff_zero, add_coeff_zero, mul_charP_coeff_zero, mul_coeff_zero,
    mul_coeff_zero, map_coeff, map_coeff, coeff_frobenius_charP, map_coeff, e, F0, rows, one_mul,
    add_zero]
  rfl

omit [IsAlgClosed 𝕜] [CharP 𝕜 l] in
theorem const_lift (x : CG l 𝕜 M r) (y : M × Fin r → O 𝕜) (h : F0 w S y = cproj x) :
    ∃ z : CG l 𝕜 M r, cproj z = y ∧ Fc w S z = x := by
  obtain ⟨z, h1, h2⟩ := Fc_solve w S r (fun k => if k.2 = 0 then y k.1 else 0) (ofG x) (by
    intro k hk
    have h0 := (crk_lt_iff k).mp hk
    have e : cproj (toG (l := l) (fun k : CKey M r => if k.2 = 0 then y k.1 else 0)) = y := by
      funext i
      have h1 : cproj (toG (l := l) (fun k : CKey M r => if k.2 = 0 then y k.1 else 0)) i =
        (WittVector.mk l fun n => if n = 0 then y i else 0).coeff 0 := rfl
      rw [h1, coeff_mk]
      exact ite_eq_left rfl
    have e1 := congrFun (cproj_Fc w S
      (toG (l := l) (fun k : CKey M r => if k.2 = 0 then y k.1 else 0))) k.1
    rw [e, h] at e1
    unfold ofG
    rw [h0]
    exact e1)
  refine ⟨toG z, ?_, by rw [h2, to_of]⟩
  funext i
  have h3 : cproj (toG (l := l) z) i = (WittVector.mk l fun n => z (i, n)).coeff 0 := rfl
  rw [h3, coeff_mk]
  exact (h1 (i, 0) ((crk_lt_iff _).mpr rfl)).trans (ite_eq_left rfl)

omit [IsAlgClosed 𝕜] [CharP 𝕜 l] in
theorem F0_dense (P : MvPolynomial (M × Fin r) (O 𝕜))
    (h : ∀ n, ∀ y, (F0 w S)^[n] y = 0 → MvPolynomial.eval y P = 0) : P = 0 := by
  classical
  obtain ⟨s, Q, rfl⟩ := MvPolynomial.exists_finset_rename P
  let K := s.image Prod.fst
  let e : s → K × Fin r := fun i =>
    (⟨i.val.1, Finset.mem_image.mpr ⟨i.val, i.2, rfl⟩⟩, i.val.2)
  have ei : Function.Injective e := fun i j hij => Subtype.ext
    (Prod.ext (congrArg (fun z : K × Fin r => z.1.val) hij)
      (congrArg (fun z : K × Fin r => z.2) hij))
  let S' : (K × Fin r → O 𝕜) → K × Fin r → O 𝕜 := fun y =>
    rows l (fun i : K × Fin r => w.world.c ((S.a i.2).coeff 0))
      (fun i => w.world.c ((S.b i.2).coeff 0)) (fun _ => 1) cpar (w.σ ∘ y)
  let ext : (K × Fin r → O 𝕜) → M × Fin r → O 𝕜 := fun y i =>
    if hi : i.1 ∈ K then y (⟨i.1, hi⟩, i.2) else 0
  have ext_app : ∀ y (i : K × Fin r), ext y (i.1.val, i.2) = y i := fun y i => dite_eq_left i.1.2
  have semi : Function.Semiconj ext S' (F0 w S) := by
    intro y
    funext i
    by_cases hi : i.1 ∈ K
    · have hp1 : (cpar i).elim 0 (w.σ ∘ ext y) =
          (cpar ((⟨i.1, hi⟩, i.2) : K × Fin r)).elim 0 (w.σ ∘ y) := by
        unfold cpar
        by_cases h0 : 0 < i.2.val
        · simp only [h0, dite_true, Option.elim_some, Function.comp_apply]
          exact congrArg w.σ (ext_app y (⟨i.1, hi⟩, _))
        · simp only [h0, dite_false, Option.elim_none]
      have hv : ext y i = y (⟨i.1, hi⟩, i.2) := dite_eq_left hi
      change (if hi : i.1 ∈ K then S' y (⟨i.1, hi⟩, i.2) else 0) = _
      rw [dite_eq_left hi]
      simp only [S', F0, rows, hp1, Function.comp_apply, hv]
    · have hv : ∀ j, ext y (i.1, j) = 0 := fun j => dite_eq_right hi
      have hp1 : (cpar i).elim 0 (w.σ ∘ ext y) = 0 := by
        unfold cpar
        by_cases h0 : 0 < i.2.val
        · simp only [h0, dite_true, Option.elim_some, Function.comp_apply, hv, map_zero]
        · simp only [h0, dite_false, Option.elim_none]
      change (if hi : i.1 ∈ K then S' y (⟨i.1, hi⟩, i.2) else 0) = _
      rw [dite_eq_right hi]
      simp only [F0, rows, hp1, Function.comp_apply]
      rw [show ext y i = 0 from hv i.2, map_zero, mul_zero, zero_pow hp.out.ne_zero, mul_zero,
        mul_zero, add_zero, add_zero]
  have cn : ∀ {c : 𝕜}, c ≠ 0 → w.world.c c ≠ 0 := fun h => (map_ne_zero w.world.c).mpr h
  have den := rows_dense (l := l) w.σ (fun i : K × Fin r => w.world.c ((S.a i.2).coeff 0))
    (fun i => w.world.c ((S.b i.2).coeff 0)) (fun _ => 1) cpar (fun i => i.2.val)
    (fun i j h => by have := (cpar_some h).2; omega) (fun i => cn (S.a0 _)) (fun i => cn (S.b0 _))
  have hQ : Q = 0 := by
    apply MvPolynomial.rename_injective e ei
    rw [map_zero]
    apply den
    rintro y ⟨n, -, hy⟩
    rw [MvPolynomial.eval_rename]
    have h1 := h n (ext y) (by
      rw [← semi.iterate_right n y]
      rw [show S'^[n] y = 0 from hy]
      funext i
      change (if hi : i.1 ∈ K then (0 : K × Fin r → O 𝕜) (⟨i.1, hi⟩, i.2) else 0) = 0
      split <;> rfl)
    rw [MvPolynomial.eval_rename] at h1
    rw [← h1]
    congr 2
    funext i
    exact (ext_app y (e i)).symm
  rw [hQ, map_zero]

omit [IsAlgClosed 𝕜] [CharP 𝕜 l] in
/-- Property (c) of the scalar order: the kernels of the iterates are dense at level zero. -/
theorem const_dense (P : MvPolynomial (M × Fin r) (O 𝕜))
    (h : ∀ n, ∀ x ∈ II168.level (Fc w S) n, MvPolynomial.eval (cproj x) P = 0) : P = 0 := by
  apply F0_dense w S P
  intro n y hy
  obtain ⟨z, rfl, hz⟩ := II164.liftKernel (Fc w S) (F0 w S) cproj (map_zero cproj)
    (const_lift w S) n y hy
  exact h n z hz

/-- The pure translations of coordinate `k`. -/
def bandC (k : CKey M r) : AddSubgroup (CG l 𝕜 M r) where
  carrier := {g | ∀ i, crk i ≤ crk k → i ≠ k → ofG g i = 0}
  zero_mem' := fun i _ _ => zero_coeff _ _ _
  add_mem' := by
    intro x y hx hy i hi hik
    have low : ∀ z : CG l 𝕜 M r, (∀ i, crk i ≤ crk k → i ≠ k → ofG z i = 0) →
        ∀ n < i.2, (z i.1).coeff n = 0 := fun z hz n hn =>
      hz (i.1, n) ((crk_level hn).le.trans hi)
        (fun e => by have := (crk_level (k := (i.1, n)) hn).trans_le hi; rw [e] at this; omega)
    change (x i.1 + y i.1).coeff i.2 = 0
    rw [(add_of_low_zero (low x hx) (low y hy)).2]
    have h1 := hx i hi hik
    have h2 := hy i hi hik
    unfold ofG at h1 h2
    rw [h1, h2, add_zero]
  neg_mem' := by
    intro x hx i hi hik
    have low : ∀ n < i.2, (x i.1).coeff n = 0 := fun n hn =>
      hx (i.1, n) ((crk_level hn).le.trans hi)
        (fun e => by have := (crk_level (k := (i.1, n)) hn).trans_le hi; rw [e] at this; omega)
    change (-x i.1).coeff i.2 = 0
    rw [(neg_of_low_zero low).2]
    have h1 := hx i hi hik
    unfold ofG at h1
    rw [h1, neg_zero]

omit [IsAlgClosed 𝕜] [CharP 𝕜 l] [CharP (O 𝕜) l] in
theorem bandC_low {k : CKey M r} {x : CG l 𝕜 M r} (hx : x ∈ bandC k) (i : CKey M r)
    (hi : crk i ≤ crk k) : ∀ n < i.2, (x i.1).coeff n = 0 := fun n hn =>
  hx (i.1, n) ((crk_level hn).le.trans hi)
    (fun e => by have := (crk_level (k := (i.1, n)) hn).trans_le hi; rw [e] at this; omega)

/-- The value of a pure translation. -/
def readC (k : CKey M r) : bandC (l := l) (𝕜 := 𝕜) k →+ O 𝕜 :=
  AddMonoidHom.mk' (fun x => ofG x.val k) fun x y =>
    (add_of_low_zero (bandC_low x.2 k le_rfl) (bandC_low y.2 k le_rfl)).2

omit [IsAlgClosed 𝕜] [CharP 𝕜 l] in
theorem Fc_zero_coord (k : CKey M r) (f : CKey M r → O 𝕜) (h : ∀ j, crk j < crk k → f j = 0) :
    ofG (Fc w S (toG f)) k =
      w.world.c ((S.a k.1.2).coeff 0 ^ l ^ k.2) * w.σ (f k) +
        w.world.c ((S.b k.1.2).coeff 0 ^ l ^ k.2) * w.σ (f k) ^ l := by
  obtain ⟨Q, hQ, e⟩ := Fc_coord w S k
  have h0 : ofG (Fc w S (toG (0 : CKey M r → O 𝕜))) k = 0 := by
    have : toG (l := l) (0 : CKey M r → O 𝕜) = 0 := by
      funext i
      ext n
      exact (congrFun (coeff_mk _ _) _).trans (zero_coeff _ _ _).symm
    rw [this, map_zero]
    exact zero_coeff _ _ _
  rw [e] at h0
  simp only [Pi.zero_apply, map_zero, mul_zero, zero_pow hp.out.ne_zero, zero_add] at h0
  rw [e, hQ f 0 (fun j hj => h j hj), h0, add_zero]

omit [IsAlgClosed 𝕜] [CharP 𝕜 l] in
theorem const_band (X : M × Fin r → WittVector l (E 𝕜)) (k : CKey M r) (hk : 0 < grk k) :
    ∃ (V : AddSubgroup (CG l 𝕜 M r)) (p : V →+ O 𝕜) (a b : O 𝕜), a ≠ 0 ∧ b ≠ 0 ∧
      (∀ x : V, cproj x.val = 0) ∧
      (∀ x : V, ∀ y : O 𝕜, a * w.σ y + b * (w.σ y) ^ l = p x →
        ∃ z : V, p z = y ∧ Fc w S z.val = x.val) ∧
      ∀ x : V, (∀ i, grk i ≤ grk k → i ≠ k → Zc X x.val i = Zc X 0 i) ∧
        Zc X x.val k = Zc X 0 k + inc 𝕜 (p x) := by
  classical
  have hk2 : k.2 ≠ 0 := fun e => hk.ne' (grk_eq_zero.mpr e)
  have Zadd : ∀ (x : CG l 𝕜 M r), x ∈ bandC k → ∀ i, crk i ≤ crk k →
      Zc X x i = Zc X 0 i + inc 𝕜 (ofG x i) := by
    intro x hx i hi
    unfold Zc
    rw [(add_pure (X i.1) (fun n hn => by rw [map_coeff, bandC_low hx i hi n hn, map_zero])).2,
      Pi.zero_apply, map_zero, add_zero, map_coeff]
    rfl
  refine ⟨bandC k, readC k, w.world.c ((S.a k.1.2).coeff 0 ^ l ^ k.2),
    w.world.c ((S.b k.1.2).coeff 0 ^ l ^ k.2), (map_ne_zero w.world.c).mpr (pow_ne_zero _ (S.a0 _)),
    (map_ne_zero w.world.c).mpr (pow_ne_zero _ (S.b0 _)), ?_, ?_, ?_⟩
  · intro x
    funext i
    have h1 : crk ((i, 0) : CKey M r) < r := (crk_lt_iff _).mpr rfl
    exact x.2 (i, 0) (h1.le.trans (crk_ge hk2)) (fun e => hk2 (congrArg Prod.snd e).symm)
  · intro x y hy
    obtain ⟨z, h1, h2⟩ := Fc_solve w S (crk k + 1) (fun i => if i = k then y else 0) (ofG x.val) (by
      intro i hi
      have hi' : crk i ≤ crk k := Nat.lt_succ_iff.mp hi
      rw [Fc_zero_coord w S i _ fun j hj => ite_eq_right fun e => by
        rw [e] at hj
        omega]
      by_cases hik : i = k
      · rw [ite_eq_left hik, hik]
        exact hy
      · rw [ite_eq_right hik, map_zero, mul_zero, zero_pow hp.out.ne_zero, mul_zero, add_zero]
        exact (x.2 i hi' hik).symm)
    have hz : toG (l := l) z ∈ bandC k := by
      intro i hi hik
      rw [of_to, h1 i (Nat.lt_succ_of_le hi)]
      exact ite_eq_right hik
    refine ⟨⟨toG z, hz⟩, ?_, by rw [h2, to_of]⟩
    change ofG (toG (l := l) z) k = y
    rw [of_to, h1 k (Nat.lt_succ_self _)]
    exact ite_eq_left rfl
  · intro x
    refine ⟨fun i hi hik => ?_, Zadd x.val x.2 k le_rfl⟩
    have hi' := crk_le_of_grk hk2 hi
    rw [Zadd x.val x.2 i hi', x.2 i hi' hik, map_zero, add_zero]

omit [IsAlgClosed 𝕜] [CharP 𝕜 l] in
/-- A subgroup that is dense at level zero is dense on all levels. -/
theorem const_raw_dense (H : AddSubgroup (CG l 𝕜 M r))
    (hH : ∀ P : MvPolynomial (M × Fin r) (O 𝕜),
      (∀ x ∈ H, MvPolynomial.eval (cproj x) P = 0) → P = 0)
    (P : MvPolynomial (CKey M r) (O 𝕜)) (h : ∀ x ∈ H, MvPolynomial.eval (ofG x) P = 0) : P = 0 := by
  classical
  obtain ⟨s, Q, rfl⟩ := MvPolynomial.exists_finset_rename P
  let K := s.image Prod.fst
  let N := s.sup Prod.snd + 1
  let Φ : CG l 𝕜 M r →+ (∀ _ : K, TruncatedWittVector l N (O 𝕜)) :=
    AddMonoidHom.mk' (fun x i => WittVector.truncate N (x i.val))
      fun x y => funext fun i => map_add _ _ _
  let e : s → Σ _ : K, Fin N := fun i =>
    ⟨⟨i.val.1, Finset.mem_image.mpr ⟨i.val, i.2, rfl⟩⟩,
      ⟨i.val.2, Nat.lt_succ_of_le (Finset.le_sup (f := Prod.snd) i.2)⟩⟩
  have ei : Function.Injective e := by
    intro i j hij
    apply Subtype.ext
    exact Prod.ext (congrArg (fun z : Σ _ : K, Fin N => z.1.val) hij)
      (congrArg (fun z : Σ _ : K, Fin N => z.2.val) hij)
  have hQ : Q = 0 := by
    apply MvPolynomial.rename_injective e ei
    rw [map_zero]
    refine witt_dense (fun _ : K => N) (fun _ => Nat.succ_pos _) (H.map Φ) ?_ _ ?_
    · intro R hR
      apply MvPolynomial.rename_injective _ (Subtype.val_injective (p := (· ∈ K)))
      rw [map_zero]
      apply hH
      intro x hx
      rw [MvPolynomial.eval_rename, ← hR (Φ x) ⟨x, hx, rfl⟩]
      congr 2
    · rintro _ ⟨x, hx, rfl⟩
      rw [MvPolynomial.eval_rename, ← h x hx, MvPolynomial.eval_rename]
      congr 2
  rw [hQ, map_zero]

/-- The universal translate of the tuple. -/
def univX (X : M × Fin r → WittVector l (E 𝕜)) (k : CKey M r) : MvPolynomial (CKey M r) (E 𝕜) :=
  (WittVector.map MvPolynomial.C (X k.1) +
    WittVector.mk l fun n => MvPolynomial.X (k.1, n)).coeff k.2

omit [IsAlgClosed 𝕜] [CharP 𝕜 l] [CharP (O 𝕜) l] in
theorem univX_eval (X : M × Fin r → WittVector l (E 𝕜)) (k : CKey M r) (y : CKey M r → E 𝕜) :
    MvPolynomial.eval y (univX X k) = (X k.1 + WittVector.mk l fun n => y (k.1, n)).coeff k.2 := by
  rw [univX, ← map_coeff, map_add]
  congr 2
  · ext n
    simp only [map_coeff, MvPolynomial.eval_C]
  · ext n
    simp only [map_coeff, coeff_mk, MvPolynomial.eval_X]

omit [IsAlgClosed 𝕜] [CharP 𝕜 l] in
/-- A polynomial vanishing on the translates of the tuple by a subgroup dense at level zero is
zero. -/
theorem const_total (X : M × Fin r → WittVector l (E 𝕜)) (H : AddSubgroup (CG l 𝕜 M r))
    (hH : ∀ P : MvPolynomial (M × Fin r) (O 𝕜),
      (∀ x ∈ H, MvPolynomial.eval (cproj x) P = 0) → P = 0)
    (P : MvPolynomial (CKey M r) (O 𝕜))
    (h : ∀ x ∈ H, MvPolynomial.eval₂Hom (inc 𝕜) (Zc X x) P = 0) : P = 0 := by
  let T : MvPolynomial (CKey M r) (E 𝕜) :=
    MvPolynomial.eval₂Hom (MvPolynomial.C.comp (inc 𝕜)) (univX X) P
  have evT : ∀ y : CKey M r → E 𝕜, MvPolynomial.eval y T =
      MvPolynomial.eval₂Hom (inc 𝕜) (fun k => MvPolynomial.eval y (univX X k)) P := by
    intro y
    unfold T
    rw [MvPolynomial.map_eval₂Hom]
    congr 2
    ext c
    simp
  have T0 : T = 0 := by
    refine dense_change (inc 𝕜) (S := ofG '' (H : Set (CG l 𝕜 M r))) ?_ T ?_
    · intro Q hQ
      exact const_raw_dense H hH Q fun x hx => hQ _ ⟨x, hx, rfl⟩
    · rintro _ ⟨x, hx, rfl⟩
      rw [evT, ← h x hx]
      congr 2
      funext k
      rw [univX_eval, Zc]
      congr 2
  apply MvPolynomial.funext
  intro z
  let zW : M × Fin r → WittVector l (E 𝕜) := fun i => WittVector.mk l fun n => inc 𝕜 (z (i, n))
  have h1 := evT (fun k => (zW k.1 - X k.1).coeff k.2)
  rw [T0, map_zero] at h1
  have e : (fun k => MvPolynomial.eval (fun k => (zW k.1 - X k.1).coeff k.2) (univX X k)) =
      inc 𝕜 ∘ z := by
    funext k
    rw [univX_eval, show (WittVector.mk l fun n => (zW k.1 - X k.1).coeff n) = zW k.1 - X k.1 from
      rfl, add_sub_cancel]
    exact congrFun (coeff_mk _ _) _
  rw [e] at h1
  apply (inc 𝕜).injective
  rw [map_zero, map_zero]
  have h2 := MvPolynomial.eval₂_comp_left (inc 𝕜) (RingHom.id (O 𝕜)) z P
  rw [RingHom.comp_id] at h2
  exact h2.trans h1.symm

omit [IsAlgClosed 𝕜] [CharP 𝕜 l] in
/-- The equation of level zero. -/
theorem const_level_zero (m : M → ℕ) (X : M × Fin r → WittVector l (E 𝕜))
    (u : M → WittVector l (O 𝕜)) (hu : ∀ i, (u i).coeff 0 = thetaO w (m i))
    (Y : M × Fin r → PowerSeries 𝕜) (hY : ∀ i, (X i).coeff 0 = ps 𝕜 (Y i))
    (eq : ∀ i, X i = WittVector.map (inc 𝕜) (cvec u i) +
      WittVector.map w.a.τ.toRingHom (Lop S ((inc 𝕜).comp w.world.c) X i)) :
    ∀ i, inc 𝕜 (cfree w m i) + rows l (inc 𝕜 ∘ fun i => w.world.c ((S.a i.2).coeff 0))
      (inc 𝕜 ∘ fun i => w.world.c ((S.b i.2).coeff 0)) (inc 𝕜 ∘ fun _ => 1) cpar
        (w.a.τ ∘ fun i => ps 𝕜 (Y i)) i = ps 𝕜 (Y i) := by
  intro i
  have : CharP (E 𝕜) l := charP_of_injective_ringHom (inc 𝕜).injective l
  have h := congrArg (fun z => z.coeff 0) (eq i)
  have e1 : (cvec u i).coeff 0 = cfree w m i := by
    unfold cvec cfree
    split
    · exact hu _
    · exact zero_coeff _ _ _
  have e2 : ((cpar i).elim 0 X).coeff 0 = (cpar i).elim 0 fun i => ps 𝕜 (Y i) := by
    cases cpar i with
    | none => exact zero_coeff _ _ _
    | some k => exact hY k
  have e3 : w.a.τ ((cpar i).elim 0 fun i => ps 𝕜 (Y i)) =
      (cpar i).elim 0 (w.a.τ ∘ fun i => ps 𝕜 (Y i)) := by
    cases cpar i with
    | none => exact map_zero _
    | some k => rfl
  have tc : ∀ c, w.a.τ (inc 𝕜 (w.world.c c)) = inc 𝕜 (w.world.c c) := fun c => by
    rw [← w.comm, sfix]
  rw [add_coeff_zero, map_coeff, map_coeff, e1, hY, Lop, add_coeff_zero, add_coeff_zero,
    add_coeff_zero, mul_charP_coeff_zero, mul_coeff_zero, mul_coeff_zero, map_coeff, map_coeff,
    coeff_frobenius_charP, hY, e2, add_zero] at h
  rw [h]
  change _ = inc 𝕜 (cfree w m i) + w.a.τ _
  rw [map_add, map_add, map_mul, map_mul, map_pow, e3]
  simp only [RingHom.comp_apply, tc, rows, Function.comp_apply, map_one, one_mul]

omit [IsAlgClosed 𝕜] [CharP 𝕜 l] [CharP (O 𝕜) l] in
theorem level_zero_restrict (m : M → ℕ) (Y : M × Fin r → PowerSeries 𝕜)
    (sol0 : ∀ i, inc 𝕜 (cfree w m i) +
      rows l (inc 𝕜 ∘ fun i => w.world.c ((S.a i.2).coeff 0))
        (inc 𝕜 ∘ fun i => w.world.c ((S.b i.2).coeff 0)) (inc 𝕜 ∘ fun _ => 1) cpar
          (w.a.τ ∘ fun i => ps 𝕜 (Y i)) i = ps 𝕜 (Y i)) (K : Finset M) (i : K × Fin r) :
    inc 𝕜 (cfree w (fun i : K => m i.val) i) +
      rows l (inc 𝕜 ∘ fun i : K × Fin r => w.world.c ((S.a i.2).coeff 0))
        (inc 𝕜 ∘ fun i => w.world.c ((S.b i.2).coeff 0)) (inc 𝕜 ∘ fun _ => 1) cpar
          (w.a.τ ∘ fun i => ps 𝕜 (Y (i.1.val, i.2))) i = ps 𝕜 (Y (i.1.val, i.2)) := by
  rw [← sol0 (i.1.val, i.2)]
  have e : (cpar i).elim 0 (w.a.τ ∘ fun i : K × Fin r => ps 𝕜 (Y (i.1.val, i.2))) =
      (cpar (i.1.val, i.2)).elim 0 (w.a.τ ∘ fun i => ps 𝕜 (Y i)) := by
    unfold cpar
    by_cases h0 : 0 < i.2.val
    · simp only [h0, dite_true, Option.elim_some, Function.comp_apply]
    · simp only [h0, dite_false, Option.elim_none]
  simp only [rows, e]
  rfl

omit [IsAlgClosed 𝕜] [CharP 𝕜 l] in
/-- From level zero to all Witt levels, for the constant system. -/
theorem const_of_level_zero [Countable M]
    (X : M × Fin r → WittVector l (E 𝕜)) (u : M → WittVector l (O 𝕜))
    (Y : M × Fin r → PowerSeries 𝕜) (hY : ∀ i, (X i).coeff 0 = ps 𝕜 (Y i))
    (eq : ∀ i, X i = WittVector.map (inc 𝕜) (cvec u i) +
      WittVector.map w.a.τ.toRingHom (Lop S ((inc 𝕜).comp w.world.c) X i))
    (fin : ∀ K : Finset M, Function.Injective (MvPolynomial.eval₂Hom (inc 𝕜)
      (fun i : K × Fin r => ps 𝕜 (Y (i.1.val, i.2))))) :
    Function.Injective (MvPolynomial.eval₂Hom (inc 𝕜) (fun k : CKey M r => (X k.1).coeff k.2)) := by
  classical
  have Z0 : Zc X 0 = fun k : CKey M r => (X k.1).coeff k.2 := by
    funext k
    rw [Zc, Pi.zero_apply, map_zero, add_zero]
  rw [← Z0]
  refine graded_generic (inc 𝕜) w.σ w.a.τ (fun z => (w.comm z).symm) (Zc X) (Fc w S) grk
    (const_shift0 X) (const_motion0 w S X u eq) (const_shift X) (const_motion w S X u eq) cproj
    (const_dense w S) (const_band w S X) (const_total X) ?_
  rw [injective_iff_map_eq_zero]
  intro P hP
  obtain ⟨s, Q, rfl⟩ := MvPolynomial.exists_finset_rename P
  let K := s.image fun i => i.val.1.1
  let e : s → K × Fin r := fun i =>
    (⟨i.val.val.1.1, Finset.mem_image.mpr ⟨i.val, i.2, rfl⟩⟩, i.val.val.1.2)
  have lev0 : ∀ i : {k : CKey M r | grk k = 0}, i.val.2 = 0 := fun i => grk_eq_zero.mp i.2
  have ei : Function.Injective e := by
    intro i j hij
    apply Subtype.ext
    apply Subtype.ext
    refine Prod.ext (Prod.ext (congrArg (fun z : K × Fin r => z.1.val) hij)
      (congrArg (fun z : K × Fin r => z.2) hij)) ?_
    rw [lev0, lev0]
  have hQ : Q = 0 := by
    apply MvPolynomial.rename_injective e ei
    apply fin K
    rw [map_zero, map_zero, MvPolynomial.eval₂Hom_rename, ← hP, MvPolynomial.eval₂Hom_rename]
    congr 2
    funext i
    simp only [Function.comp_apply, Z0, lev0, hY]
    rfl
  rw [hQ, map_zero]

omit [IsAlgClosed 𝕜] [CharP 𝕜 l] in
/-- **Lemma `mixed:reduction` (Article II, Lemma 5.9) for the constant system alone.** If the Witt
coordinates of `X` (all levels) are algebraically dependent over `Ω`, then the level-zero
coordinates at finitely many sites carry a relation `P(X) ∈ Ω` with `P` additive over `Ω`, with a
nonzero linear term, and `P(LY) = λ (σP)(Y) + μ (σP)(Y)^ℓ`, `λ ≠ 0` (`II168.Relation`). No condition
on the sites is used. -/
theorem const_reduction [Countable M] (m : M → ℕ)
    (X : M × Fin r → WittVector l (E 𝕜)) (u : M → WittVector l (O 𝕜))
    (hu : ∀ i, (u i).coeff 0 = thetaO w (m i))
    (Y : M × Fin r → PowerSeries 𝕜) (hY : ∀ i, (X i).coeff 0 = ps 𝕜 (Y i))
    (eq : ∀ i, X i = WittVector.map (inc 𝕜) (cvec u i) +
      WittVector.map w.a.τ.toRingHom (Lop S ((inc 𝕜).comp w.world.c) X i))
    (dep : ¬ Function.Injective
      (MvPolynomial.eval₂Hom (inc 𝕜) (fun k : CKey M r => (X k.1).coeff k.2))) :
    ∃ K : Finset M, II168.Relation l (inc 𝕜) w.σ (fun i : K × Fin r => ps 𝕜 (Y (i.1.val, i.2)))
      (rows l (fun i => w.world.c ((S.a i.2).coeff 0)) (fun i => w.world.c ((S.b i.2).coeff 0))
        (fun _ => 1) cpar) := by
  by_contra no
  push Not at no
  refine dep (const_of_level_zero w S X u Y hY eq fun K => ?_)
  rw [injective_iff_map_eq_zero]
  by_contra hne
  push Not at hne
  obtain ⟨P, hP, P0⟩ := hne
  have cn : ∀ {c : 𝕜}, c ≠ 0 → w.world.c c ≠ 0 := fun h => (map_ne_zero w.world.c).mpr h
  exact no K (relation_of_dependence (l := l) (inc 𝕜) w.σ w.a.τ (fun z => (w.comm z).symm)
    (fun i : K × Fin r => w.world.c ((S.a i.2).coeff 0)) (fun i => w.world.c ((S.b i.2).coeff 0))
    (fun _ => 1) cpar (fun i => i.2.val) (fun i j h => by have := (cpar_some h).2; omega)
    (fun i => cn (S.a0 _)) (fun i => cn (S.b0 _)) _ (cfree w fun i : K => m i.val)
    (level_zero_restrict w S m Y (const_level_zero w S m X u hu Y hY eq) K) ⟨P, P0, hP⟩)

variable [Algebra (ZMod l) 𝕜] [Algebra.IsAlgebraic (ZMod l) 𝕜]

/-- **Lemma `mixed:diffgen` (Article II, Lemma 5.10) on all Witt levels.** `X` is a solution of
`X = Φ_c(σ X)` on a set `M` of constant sites `m i` (injective, `q ∤ m i`, `ℓ ∤ m i`), whose
level-zero input is `Θ_{0,1}(x^{m i})` and whose level-zero coordinates are power series. All its
Witt coordinates are algebraically independent over `Ω`. -/
theorem const_witt_generic [Countable M] (unitq : (q : 𝕜) ≠ 0) (m : M → ℕ)
    (minj : Function.Injective m) (mq : ∀ i, ¬ q ∣ m i) (mc : ∀ i, (m i : 𝕜) ≠ 0)
    (X : M × Fin r → WittVector l (E 𝕜)) (u : M → WittVector l (O 𝕜))
    (hu : ∀ i, (u i).coeff 0 = thetaO w (m i))
    (Y : M × Fin r → PowerSeries 𝕜) (hY : ∀ i, (X i).coeff 0 = ps 𝕜 (Y i))
    (eq : ∀ i, X i = WittVector.map (inc 𝕜) (cvec u i) +
      WittVector.map w.a.τ.toRingHom (Lop S ((inc 𝕜).comp w.world.c) X i)) :
    Function.Injective (MvPolynomial.eval₂Hom (inc 𝕜) (fun k : CKey M r => (X k.1).coeff k.2)) := by
  have sol0 := const_level_zero w S m X u hu Y hY eq
  refine const_of_level_zero w S X u Y hY eq fun K => ?_
  exact const_zero_generic w (fun i : K => m i.val) (fun j => (S.a j).coeff 0)
    (fun j => (S.b j).coeff 0) unitq (fun i j h => Subtype.ext (minj h)) (fun i => mq _)
    (fun i => mc _) S.a0 S.b0 (fun i => Y (i.1.val, i.2)) (level_zero_restrict w S m Y sol0 K)

end CandidateII.Mixed
