import CandidateII.Mixed.JointLayer
import CandidateII.Mixed.JointTotal

/-!
# Joint genericity of all scalar coordinates (Article II, Lemma `mixed:gluing`, first part)

`joint_scalar_generic`: all scalar reduced Witt coordinates of an actual variable rectangle and all
reduced Witt coordinates of the constant system, on all levels, are algebraically independent
over `Ω`: the printed "`π X` is generic".
-/

set_option autoImplicit false

noncomputable section
namespace CandidateII.Mixed

open II105 II106 II108 II150 II151 II153 II155 II156 II161 II164 II166 II154 II159 II162 II157
open II168 II169 Finset MvPolynomial
open scoped Classical

section Abstract
variable {G G' Key Key' B B' Ω E : Type} [AddCommGroup G] [AddCommGroup G'] [Field Ω] [Field E]

/-- The level-zero projection of a product. -/
def sumPi (π : G →+ (B → Ω)) (π' : G' →+ (B' → Ω)) : G × G' →+ (B ⊕ B' → Ω) :=
  AddMonoidHom.mk' (fun x => Sum.elim (π x.1) (π' x.2)) (by
    intro x y
    funext i
    rcases i with i | i
    · exact congrFun (map_add π x.1 y.1) i
    · exact congrFun (map_add π' x.2 y.2) i)

theorem sumPi_apply (π : G →+ (B → Ω)) (π' : G' →+ (B' → Ω)) (x : G × G') :
    sumPi π π' x = Sum.elim (π x.1) (π' x.2) := rfl

/-- Pure translations of the coordinate `k` (the input `band` of `graded_generic`). -/
def Band (ι : Ω →+* E) (σ : Ω ≃+* Ω) (l : ℕ) (F : G →+ G) (π : G →+ (B → Ω)) (Z : G → Key → E)
    (rk : Key → ℕ) (k : Key) : Prop :=
  ∃ (V : AddSubgroup G) (p : V →+ Ω) (a b : Ω), a ≠ 0 ∧ b ≠ 0 ∧
    (∀ x : V, π x.val = 0) ∧
    (∀ x : V, ∀ y : Ω, a * σ y + b * (σ y) ^ l = p x → ∃ z : V, p z = y ∧ F z.val = x.val) ∧
    ∀ x : V, (∀ i, rk i ≤ rk k → i ≠ k → Z x.val i = Z 0 i) ∧ Z x.val k = Z 0 k + ι (p x)

variable {ι : Ω →+* E} {σ : Ω ≃+* Ω} {l : ℕ} {F : G →+ G} {F' : G' →+ G'} {π : G →+ (B → Ω)}
  {π' : G' →+ (B' → Ω)} {Z : G → Key → E} {Z' : G' → Key' → E} {rk : Key → ℕ} {rk' : Key' → ℕ}

theorem band_left {k : Key} (h : Band ι σ l F π Z rk k) :
    Band ι σ l (F.prodMap F') (sumPi π π') (fun x => Sum.elim (Z x.1) (Z' x.2)) (Sum.elim rk rk')
      (Sum.inl k) := by
  obtain ⟨V, p, a, b, ha, hb, null, lift, pur⟩ := h
  let V' : AddSubgroup (G × G') := V.prod ⊥
  have m1 : ∀ x : V', x.val.1 ∈ V := fun x => (AddSubgroup.mem_prod.mp x.2).1
  have m2 : ∀ x : V', x.val.2 = 0 := fun x =>
    AddSubgroup.mem_bot.mp (AddSubgroup.mem_prod.mp x.2).2
  let p' : V' →+ Ω := AddMonoidHom.mk' (fun x => p ⟨x.val.1, m1 x⟩)
    (fun x y => map_add p ⟨x.val.1, m1 x⟩ ⟨y.val.1, m1 y⟩)
  refine ⟨V', p', a, b, ha, hb, fun x => ?_, fun x y hy => ?_, fun x => ⟨?_, ?_⟩⟩
  · have h1 : π x.val.1 = 0 := null ⟨x.val.1, m1 x⟩
    have h2 : π' x.val.2 = 0 := by rw [m2 x, map_zero]
    funext i
    rcases i with i | i
    · exact congrFun h1 i
    · exact congrFun h2 i
  · obtain ⟨z, hz, ez⟩ := lift ⟨x.val.1, m1 x⟩ y hy
    refine ⟨⟨(z.val, 0), AddSubgroup.mem_prod.mpr ⟨z.2, AddSubgroup.zero_mem _⟩⟩, hz,
      Prod.ext ez ?_⟩
    exact (map_zero F').trans (m2 x).symm
  · rintro (i | i) hi hik
    · exact (pur ⟨x.val.1, m1 x⟩).1 i hi fun h => hik (congrArg Sum.inl h)
    · exact congrArg (fun z => Z' z i) (m2 x)
  · exact (pur ⟨x.val.1, m1 x⟩).2

theorem band_right {k : Key'} (h : Band ι σ l F' π' Z' rk' k) :
    Band ι σ l (F.prodMap F') (sumPi π π') (fun x => Sum.elim (Z x.1) (Z' x.2)) (Sum.elim rk rk')
      (Sum.inr k) := by
  obtain ⟨V, p, a, b, ha, hb, null, lift, pur⟩ := h
  let V' : AddSubgroup (G × G') := (⊥ : AddSubgroup G).prod V
  have m1 : ∀ x : V', x.val.2 ∈ V := fun x => (AddSubgroup.mem_prod.mp x.2).2
  have m2 : ∀ x : V', x.val.1 = 0 := fun x =>
    AddSubgroup.mem_bot.mp (AddSubgroup.mem_prod.mp x.2).1
  let p' : V' →+ Ω := AddMonoidHom.mk' (fun x => p ⟨x.val.2, m1 x⟩)
    (fun x y => map_add p ⟨x.val.2, m1 x⟩ ⟨y.val.2, m1 y⟩)
  refine ⟨V', p', a, b, ha, hb, fun x => ?_, fun x y hy => ?_, fun x => ⟨?_, ?_⟩⟩
  · have h1 : π' x.val.2 = 0 := null ⟨x.val.2, m1 x⟩
    have h2 : π x.val.1 = 0 := by rw [m2 x, map_zero]
    funext i
    rcases i with i | i
    · exact congrFun h2 i
    · exact congrFun h1 i
  · obtain ⟨z, hz, ez⟩ := lift ⟨x.val.2, m1 x⟩ y hy
    refine ⟨⟨(0, z.val), AddSubgroup.mem_prod.mpr ⟨AddSubgroup.zero_mem _, z.2⟩⟩, hz,
      Prod.ext ?_ ez⟩
    exact (map_zero F).trans (m2 x).symm
  · rintro (i | i) hi hik
    · exact congrArg (fun z => Z z i) (m2 x)
    · exact (pur ⟨x.val.2, m1 x⟩).1 i hi fun h => hik (congrArg Sum.inr h)
  · exact (pur ⟨x.val.2, m1 x⟩).2

theorem sum_dense
    (h : ∀ P : MvPolynomial B Ω, (∀ n, ∀ x ∈ II168.level F n, eval (π x) P = 0) → P = 0)
    (h' : ∀ P : MvPolynomial B' Ω, (∀ n, ∀ x ∈ II168.level F' n, eval (π' x) P = 0) → P = 0)
    (P : MvPolynomial (B ⊕ B') Ω)
    (hP : ∀ n, ∀ x ∈ II168.level (F.prodMap F') n, eval (sumPi π π' x) P = 0) : P = 0 :=
  prod_dense F F' π π' h h' P hP

theorem motion_alg (l : ℕ) {z p q e y : E} (h : y = p * z + q * z ^ l + e) :
    y - p * z - q * z ^ l = e := by
  rw [h]
  ring

end Abstract

variable {K L : Type} [Field K] [CharZero K] [NormedField L]
    {l q m M J : ℕ} [hp : Fact l.Prime] [NormedAlgebra ℚ_[l] L]
    {j : K →+* L} {I : Type} {G : I → Type} {N : I → Set (K × K)}
    {t : Data l q I G} {u : Fin m → Index q G N}
variable {T : Tags N G} {d : Pair l j T J} {𝕜 : Type} [Field 𝕜] [Algebra (ZMod l) 𝕜]
variable (g : Grid t j u M J) (a : Model t d) (gp : g.par = a.par)
    (r : LocalRows 𝕜 g.columns.dim) (rep : Represents g a gp r)
variable [CharP 𝕜 l] [CharP (O 𝕜) l] [IsAlgClosed 𝕜]
variable {M' : Type} {r' : ℕ} {w : Setup 𝕜 q}

/-- The rank of a scalar variable coordinate: zero at Witt level zero. -/
def vrk (k : II150.Scalar g.columns) : ℕ :=
  if II169.lev g.columns k.val = 0 then 0 else ht g.columns k.val + 1

omit [CharZero K] in
theorem vrk_eq_zero {k : II150.Scalar g.columns} : vrk g k = 0 ↔ II169.lev g.columns k.val = 0 := by
  unfold vrk
  split
  · simp [*]
  · simp [*]

omit [CharZero K] in
theorem lev_le {i k : Key g} (h : ht g.columns i ≤ ht g.columns k) :
    II169.lev g.columns i ≤ II169.lev g.columns k :=
  not_lt.mp fun H => (lowerHt _ _ _ H).not_ge h

omit [CharZero K] in
theorem vrk_lt {i k : II150.Scalar g.columns} (hk : II169.lev g.columns k.val ≠ 0)
    (h : ht g.columns i.val < ht g.columns k.val) : vrk g i < vrk g k := by
  unfold vrk
  simp only [hk, ite_false]
  split <;> omega

omit [CharZero K] in
theorem ht_le {i k : II150.Scalar g.columns} (hk : II169.lev g.columns k.val ≠ 0) (h : vrk g i ≤ vrk g k) :
    ht g.columns i.val ≤ ht g.columns k.val := by
  by_cases hi : II169.lev g.columns i.val = 0
  · exact (lowerHt _ _ _ (by omega)).le
  · unfold vrk at h
    simp only [hi, hk, ite_false] at h
    omega

/-- The scalar coordinates of the translated joint tuple. -/
def ZJ (f : II169.Frame d w) (X : M' × Fin r' → WittVector l (E 𝕜))
    (x : GW g.columns (O 𝕜) × CG l 𝕜 M' r') : II150.Scalar g.columns ⊕ CKey M' r' → E 𝕜 :=
  Sum.elim (fun k => II169.Z g a gp f x.1 k.val) (Zc X x.2)

/-- The rank of a joint coordinate. -/
def jrk : II150.Scalar g.columns ⊕ CKey M' r' → ℕ := Sum.elim (vrk g) grk

/-- The variable scalar keys of smaller height. -/
abbrev Low (k : II150.Scalar g.columns) := {i : II150.Scalar g.columns // ht g.columns i.val < ht g.columns k.val}

variable (f : II169.Frame d w) (X : M' × Fin r' → WittVector l (E 𝕜))

omit [CharP 𝕜 l] [CharP (O 𝕜) l] [IsAlgClosed 𝕜] in
theorem low_poly (k : II150.Scalar g.columns) {R : Set (II150.Scalar g.columns ⊕ CKey M' r')}
    (hR : ∀ i : II150.Scalar g.columns, ht g.columns i.val < ht g.columns k.val → Sum.inl i ∈ R)
    (P : MvPolynomial (Low g k) (O 𝕜)) :
    (fun x : GW g.columns (O 𝕜) × CG l 𝕜 M' r' =>
      eval₂Hom (inc 𝕜) (II169.Z g a gp f x.1 ∘ fun i : Low g k => i.val.val) P) ∈
      polyIn (inc 𝕜) (ZJ g a gp f X) R :=
  eval_mem (inc 𝕜) const_mem_polyIn
    (fun (i : Low g k) (x : GW g.columns (O 𝕜) × CG l 𝕜 M' r') => II169.Z g a gp f x.1 i.val.val)
    (fun i => coord_mem_polyIn (Z := ZJ g a gp f X) (hR i.val i.2)) P

variable {S : ConstWeights l 𝕜 M' r'}

variable [Algebra.IsAlgebraic (ZMod l) 𝕜]

omit [CharZero K] in
theorem low_inj (k : II150.Scalar g.columns) :
    Function.Injective (fun i : Low g k => i.val.val) :=
  Subtype.val_injective.comp Subtype.val_injective

omit [CharZero K] in
theorem low_cov (k i : II150.Scalar g.columns) (hi : ht g.columns i.val < ht g.columns k.val) :
    ∃ b : Low g k, b.val.val = i.val := ⟨⟨i, hi⟩, rfl⟩

omit [CharZero K] in
theorem low_zero (k : II150.Scalar g.columns) (hk : vrk g k = 0) (i : II150.Scalar g.columns)
    (hi : ht g.columns i.val < ht g.columns k.val) :
    (Sum.inl i : II150.Scalar g.columns ⊕ CKey M' r') ∈ {i | jrk g i = 0} :=
  (vrk_eq_zero g).mpr (Nat.le_zero.mp ((lev_le g hi.le).trans_eq ((vrk_eq_zero g).mp hk)))

omit [CharZero K] in
theorem low_pos (k : II150.Scalar g.columns) (hk : 0 < vrk g k) (i : II150.Scalar g.columns)
    (hi : ht g.columns i.val < ht g.columns k.val) :
    (Sum.inl i : II150.Scalar g.columns ⊕ CKey M' r') ∈
      {i | jrk g i < jrk (M' := M') (r' := r') g (Sum.inl k)} :=
  vrk_lt g (fun e => hk.ne' ((vrk_eq_zero g).mpr e)) hi

omit [CharP 𝕜 l] [CharP (O 𝕜) l] [IsAlgClosed 𝕜] [Algebra.IsAlgebraic (ZMod l) 𝕜] in
set_option maxHeartbeats 1000000 in
theorem joint_shift0 (k : II150.Scalar g.columns ⊕ CKey M' r') (hk : jrk g k = 0)
    (h : GW g.columns (O 𝕜) × CG l 𝕜 M' r') :
    (fun x => ZJ g a gp f X (x + h) k) ∈ polyIn (inc 𝕜) (ZJ g a gp f X) {i | jrk g i = 0} := by
  rcases k with k | k
  · obtain ⟨P, hP⟩ := shiftStep g a gp f k.val k.property _ (low_inj g k) (low_cov g k) h.1
    have H := add_mem (coord_mem_polyIn (ι := inc 𝕜) (Z := ZJ g a gp f X) (k := Sum.inl k)
      (S := {i | jrk g i = 0}) hk) (low_poly g a gp f X k (low_zero g k hk) P)
    convert H using 1
    funext x
    exact hP x.1
  · exact polyIn_pull (Z := Zc X) (Z' := ZJ g a gp f X)
      (f := fun x => Zc X (x + h.2) k) Prod.snd Sum.inr (fun k hk => hk)
      (fun _ _ => rfl) (const_shift0 X k hk h.2)

omit [CharP 𝕜 l] [IsAlgClosed 𝕜] [Algebra.IsAlgebraic (ZMod l) 𝕜] in
set_option maxHeartbeats 1000000 in
theorem joint_shift (k : II150.Scalar g.columns ⊕ CKey M' r') (hk : 0 < jrk g k)
    (h : GW g.columns (O 𝕜) × CG l 𝕜 M' r') :
    (fun x => ZJ g a gp f X (x + h) k - ZJ g a gp f X x k) ∈
      polyIn (inc 𝕜) (ZJ g a gp f X) {i | jrk g i < jrk g k} := by
  rcases k with k | k
  · obtain ⟨P, hP⟩ := shiftStep g a gp f k.val k.property _ (low_inj g k) (low_cov g k) h.1
    have H := low_poly g a gp f X k (low_pos g k hk) P
    convert H using 1
    funext x
    exact sub_eq_iff_eq_add'.mpr (hP x.1)
  · exact polyIn_pull (Z := Zc X) (Z' := ZJ g a gp f X)
      (f := fun x => Zc X (x + h.2) k - Zc X x k) Prod.snd Sum.inr (fun k hk => hk)
      (fun _ _ => rfl) (const_shift X k hk h.2)

variable (ut : M' → WittVector l (O 𝕜))

omit [IsAlgClosed 𝕜] [Algebra.IsAlgebraic (ZMod l) 𝕜] in
set_option maxHeartbeats 1000000 in
theorem joint_motion0 (co : Coherent w.a.pos a)
    (eq : ∀ i, X i = WittVector.map (inc 𝕜) (cvec ut i) +
      WittVector.map w.a.τ.toRingHom (Lop S ((inc 𝕜).comp w.world.c) X i))
    (k : II150.Scalar g.columns ⊕ CKey M' r') (hk : jrk g k = 0) :
    (fun x => w.a.τ.symm (ZJ g a gp f X (((hom g a gp r rep w).prodMap (Fc w S)) x) k)) ∈
      polyIn (inc 𝕜) (ZJ g a gp f X) {i | jrk g i = 0} := by
  rcases k with k | k
  · obtain ⟨P, hP⟩ := motionStep g a gp r rep f k.val k.property _ (low_inj g k) (low_cov g k) co
    have c0 := coord_mem_polyIn (ι := inc 𝕜) (Z := ZJ g a gp f X) (k := Sum.inl k)
      (S := {i | jrk g i = 0}) hk
    have H := add_mem (add_mem
      (mul_mem (const_mem_polyIn (w.σ.symm (II169.weight g w t.A k.val))) c0)
      (mul_mem (const_mem_polyIn (w.σ.symm (II169.weight g w t.B k.val))) (pow_mem c0 l)))
      (low_poly g a gp f X k (low_zero g k hk) P)
    convert H using 1
    funext x
    exact hP x.1
  · exact polyIn_pull (Z := Zc X) (Z' := ZJ g a gp f X)
      (f := fun x => w.a.τ.symm (Zc X (Fc w S x) k)) Prod.snd Sum.inr (fun k hk => hk)
      (fun _ _ => rfl) (const_motion0 w S X ut eq k hk)

omit [IsAlgClosed 𝕜] [Algebra.IsAlgebraic (ZMod l) 𝕜] in
set_option maxHeartbeats 1000000 in
theorem joint_motion (test : II106.tests 𝕜 t) (co : Coherent w.a.pos a)
    (eq : ∀ i, X i = WittVector.map (inc 𝕜) (cvec ut i) +
      WittVector.map w.a.τ.toRingHom (Lop S ((inc 𝕜).comp w.world.c) X i))
    (k : II150.Scalar g.columns ⊕ CKey M' r') (hk : 0 < jrk g k) :
    ∃ a' b' : O 𝕜, b' ≠ 0 ∧
      (fun x => w.a.τ.symm (ZJ g a gp f X (((hom g a gp r rep w).prodMap (Fc w S)) x) k) -
        inc 𝕜 a' * ZJ g a gp f X x k - inc 𝕜 b' * ZJ g a gp f X x k ^ l) ∈
        polyIn (inc 𝕜) (ZJ g a gp f X) {i | jrk g i < jrk g k} := by
  rcases k with k | k
  · obtain ⟨P, hP⟩ := motionStep g a gp r rep f k.val k.property _ (low_inj g k) (low_cov g k) co
    refine ⟨w.σ.symm (II169.weight g w t.A k.val), w.σ.symm (II169.weight g w t.B k.val),
      (map_ne_zero w.σ.symm).mpr (weight_ne g w test k.val).2, ?_⟩
    have H := low_poly g a gp f X k (low_pos g k hk) P
    convert H using 1
    funext x
    exact motion_alg l (hP x.1)
  · obtain ⟨a', b', hb, H⟩ := const_motion w S X ut eq k hk
    exact ⟨a', b', hb, polyIn_pull (Z := Zc X) (Z' := ZJ g a gp f X)
      (f := fun x => w.a.τ.symm (Zc X (Fc w S x) k) - inc 𝕜 a' * Zc X x k -
        inc 𝕜 b' * Zc X x k ^ l) Prod.snd Sum.inr (fun k hk => hk) (fun _ _ => rfl) H⟩

omit [Algebra.IsAlgebraic (ZMod l) 𝕜] in
set_option maxHeartbeats 1000000 in
theorem joint_dense (loc : Local21 t w.world) (cop : Nat.Coprime q l) (test : II106.tests 𝕜 t)
    (P : MvPolynomial (Fin g.columns.count ⊕ (M' × Fin r')) (O 𝕜))
    (hP : ∀ n, ∀ x ∈ II168.level ((hom g a gp r rep w).prodMap (Fc w S)) n,
      eval (sumPi (II169.first g.columns) cproj x) P = 0) : P = 0 :=
  sum_dense (firstDense g a gp r rep w loc cop test) (const_dense w S) P hP

omit [Algebra.IsAlgebraic (ZMod l) 𝕜] in
set_option maxHeartbeats 1000000 in
theorem var_band (cop : Nat.Coprime q l) (test : II106.tests 𝕜 t)
    (k : II150.Scalar g.columns) (hk : 0 < vrk g k) :
    Band (inc 𝕜) w.σ l (hom g a gp r rep w) (II169.first g.columns)
      (fun x (k : II150.Scalar g.columns) => II169.Z g a gp f x k.val) (vrk g) k := by
  have hk2 : II169.lev g.columns k.val ≠ 0 := fun e => hk.ne' ((vrk_eq_zero g).mpr e)
  have ne := weight_ne g w test k.val
  refine ⟨band g a gp f k.val, readOut g a gp f k.val, II169.weight g w t.A k.val,
    II169.weight g w t.B k.val, ne.1, ne.2,
    fun x => bandNull g a gp f k.val (Nat.pos_of_ne_zero hk2) x,
    fun x y hy => II169.pure g a gp r rep w f k.val k.property cop test x y hy,
    fun x => ⟨fun i hi hik => ?_, ?_⟩⟩
  · have n : i.val ≠ k.val := fun h => hik (Subtype.ext h)
    have h := Zpure g a gp f k.val x i.val (ht_le g hk2 hi)
    rw [ite_eq_right n, add_zero] at h
    exact h
  · have h := Zpure g a gp f k.val x k.val le_rfl
    rw [ite_eq_left rfl] at h
    exact h

omit [Algebra.IsAlgebraic (ZMod l) 𝕜] in
set_option maxHeartbeats 1000000 in
theorem joint_band (cop : Nat.Coprime q l) (test : II106.tests 𝕜 t)
    (k : II150.Scalar g.columns ⊕ CKey M' r') (hk : 0 < jrk g k) :
    Band (inc 𝕜) w.σ l ((hom g a gp r rep w).prodMap (Fc w S))
      (sumPi (II169.first g.columns) cproj) (ZJ g a gp f X) (jrk g) k := by
  rcases k with k | k
  · have h := band_left (F' := Fc w S) (π' := cproj) (Z' := Zc X) (rk' := grk)
      (var_band g a gp r rep f cop test k hk)
    exact h
  · have h0 : Band (inc 𝕜) w.σ l (Fc w S) cproj (Zc X) grk k := const_band w S X k hk
    have h := band_right (F := hom g a gp r rep w) (π := II169.first g.columns)
      (Z := fun x (k : II150.Scalar g.columns) => II169.Z g a gp f x k.val) (rk := vrk g) h0
    exact h

omit [CharP 𝕜 l] [CharP (O 𝕜) l] [IsAlgClosed 𝕜] [Algebra.IsAlgebraic (ZMod l) 𝕜] in
set_option maxHeartbeats 1000000 in
theorem joint_level_zero (Y : M' × Fin r' → PowerSeries 𝕜)
    (hY : ∀ i, (X i).coeff 0 = ps 𝕜 (Y i))
    (zero : Function.Injective (eval₂Hom (inc 𝕜)
      (Sum.elim (fun k : {k // level0 g.columns k} => II169.Z g a gp f 0 k.val.val)
        (fun i => ps 𝕜 (Y i))))) :
    Function.Injective (eval₂Hom (inc 𝕜)
      (fun k : {k | jrk (M' := M') (r' := r') g k = 0} => ZJ g a gp f X 0 k)) := by
  let e : {k | jrk (M' := M') (r' := r') g k = 0} → {k // level0 g.columns k} ⊕ (M' × Fin r') :=
    fun k => match k with
      | ⟨Sum.inl k, hk⟩ => Sum.inl ⟨k, (vrk_eq_zero g).mp hk⟩
      | ⟨Sum.inr k, _⟩ => Sum.inr k.1
  refine inj_of_comp (inc 𝕜) e ?_ _ _ ?_ zero
  · rintro ⟨k | k, hk⟩ ⟨k' | k', hk'⟩ h
    · have h1 := congrArg Subtype.val (Sum.inl.inj h)
      exact Subtype.ext (congrArg Sum.inl h1)
    · exact absurd h Sum.inl_ne_inr
    · exact absurd h Sum.inr_ne_inl
    · have h1 : k.1 = k'.1 := Sum.inr.inj h
      have h2 : k.2 = k'.2 := (grk_eq_zero.mp hk).trans (grk_eq_zero.mp hk').symm
      exact Subtype.ext (congrArg Sum.inr (Prod.ext h1 h2))
  · rintro ⟨k | k, hk⟩
    · rfl
    · have h2 : k.2 = 0 := grk_eq_zero.mp hk
      have h3 : Zc X 0 k = ps 𝕜 (Y k.1) := by
        rw [Zc, Pi.zero_apply, map_zero, add_zero, h2, hY]
      exact h3.symm

omit [Algebra.IsAlgebraic (ZMod l) 𝕜] in
set_option maxHeartbeats 1000000 in
include rep in
/-- **Lemma `mixed:gluing`, scalar part, in the frame coordinates.** -/
theorem joint_scalar_frame [Countable M'] (loc : Local21 t w.world) (cop : Nat.Coprime q l)
    (test : II106.tests 𝕜 t) (co : Coherent w.a.pos a)
    (Y : M' × Fin r' → PowerSeries 𝕜) (hY : ∀ i, (X i).coeff 0 = ps 𝕜 (Y i))
    (eq : ∀ i, X i = WittVector.map (inc 𝕜) (cvec ut i) +
      WittVector.map w.a.τ.toRingHom (Lop S ((inc 𝕜).comp w.world.c) X i))
    (zero : Function.Injective (eval₂Hom (inc 𝕜)
      (Sum.elim (fun k : {k // level0 g.columns k} => II169.Z g a gp f 0 k.val.val)
        (fun i => ps 𝕜 (Y i))))) :
    Function.Injective (eval₂Hom (inc 𝕜) (ZJ g a gp f X 0)) :=
  graded_generic (inc 𝕜) w.σ w.a.τ (fun z => (w.comm z).symm) (ZJ g a gp f X)
    ((hom g a gp r rep w).prodMap (Fc w S)) (jrk g) (joint_shift0 g a gp f X)
    (joint_motion0 g a gp r rep f X ut co eq) (joint_shift g a gp f X)
    (joint_motion g a gp r rep f X ut test co eq) (sumPi (II169.first g.columns) cproj)
    (joint_dense g a gp r rep loc cop test) (joint_band g a gp r rep f X cop test)
    (fun H hH P h => joint_total g a gp f X H (fun Q hQ => hH Q fun x hx => by
      rw [sumPi_apply]
      exact hQ x hx) P h)
    (joint_level_zero g a gp f X Y hY zero)

set_option maxHeartbeats 1000000 in
include rep in
/-- **Lemma `mixed:gluing`, scalar part ("`π X` is generic").** `X` is a solution of the constant
system as in `const_witt_generic`. All scalar reduced Witt coordinates of the variable rectangle
and all coordinates of `X` are algebraically independent over `Ω`. -/
theorem joint_scalar_generic [Countable M'] (loc : Local21 t w.world) (cop : Nat.Coprime q l)
    (test : II106.tests 𝕜 t) (co : Coherent w.a.pos a) (unitq : (q : 𝕜) ≠ 0)
    (m' : M' → ℕ) (minj : Function.Injective m') (mq : ∀ i, ¬ q ∣ m' i)
    (mc : ∀ i, (m' i : 𝕜) ≠ 0)
    (hu : ∀ i, (ut i).coeff 0 = thetaO w (m' i))
    (Y : M' × Fin r' → PowerSeries 𝕜) (hY : ∀ i, (X i).coeff 0 = ps 𝕜 (Y i))
    (eq : ∀ i, X i = WittVector.map (inc 𝕜) (cvec ut i) +
      WittVector.map w.a.τ.toRingHom (Lop S ((inc 𝕜).comp w.world.c) X i)) :
    Function.Injective (eval₂Hom (inc 𝕜)
      (Sum.elim (fun k : II150.Scalar g.columns => point g.columns w.world k.val)
        (fun k : CKey M' r' => (X k.1).coeff k.2))) := by
  obtain ⟨f⟩ := frame w d
  have sol0 := const_level_zero w S m' X ut hu Y hY eq
  have h0 := joint_layer_zero g a gp r rep w loc cop co unitq m' minj mq mc
    (fun i => (S.a i).coeff 0) (fun i => (S.b i).coeff 0) S.a0 S.b0 Y sol0
  have h1 := joint_scalar_frame g a gp r rep f X ut loc cop test co Y hY eq
    (joint_layer_frame g a gp w f _ h0)
  have Z0 : Zc X 0 = fun k : CKey M' r' => (X k.1).coeff k.2 := by
    funext k
    rw [Zc, Pi.zero_apply, map_zero, add_zero]
  have e : ZJ g a gp f X 0 = Sum.elim (fun k : II150.Scalar g.columns => II169.Z g a gp f 0 k.val)
      (fun k : CKey M' r' => (X k.1).coeff k.2) := by
    rw [← Z0]
    rfl
  rw [e] at h1
  exact joint_finish g a gp w f _ h1

end CandidateII.Mixed
