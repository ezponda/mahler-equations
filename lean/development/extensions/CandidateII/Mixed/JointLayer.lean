import CandidateII.Mixed.JointTools
import CandidateII.Mixed.JointZero
import Core.Return169

/-!
# The joint level-zero coordinates of an actual variable rectangle (Article II, Lemma 5.11)

`joint_layer_zero` instantiates `joint_zero_generic` at the actual variable tuple of a rectangle
(`II159.Grid`, reduced point `II150.point`), and passes from the coordinates adapted to the matrix
of the parameter block back to the raw level-zero scalar coordinates and to the coordinates of a
Moore frame.
-/

set_option autoImplicit false

noncomputable section
namespace CandidateII.Mixed

open II105 II106 II108 II150 II151 II153 II155 II156 II161 II164 II166 II154 II159 II162 II157
open II168 II169 Finset MvPolynomial
open scoped Classical

/-- Independence of a family with infinitely many constant sites is tested on finite sets. -/
theorem inj_of_finite_sites {Ω E A M : Type} {r : ℕ} [Field Ω] [Field E] (ι : Ω →+* E) (x : A → E)
    (y : M × Fin r → E)
    (h : ∀ s : Finset M, Function.Injective (eval₂Hom ι
      (Sum.elim x (fun i : s × Fin r => y (i.1.val, i.2))))) :
    Function.Injective (eval₂Hom ι (Sum.elim x y)) := by
  rw [injective_iff_map_eq_zero]
  intro P hP
  let s : Finset M := P.vars.toRight.image Prod.fst
  let e : A ⊕ (s × Fin r) → A ⊕ (M × Fin r) := Sum.map id fun i => (i.1.val, i.2)
  have ei : Function.Injective e := Function.Injective.sumMap Function.injective_id
    fun i k hik => Prod.ext (Subtype.ext (Prod.ext_iff.mp hik).1) (Prod.ext_iff.mp hik).2
  obtain ⟨Q, hPQ⟩ := exists_rename_eq_of_vars_subset_range P e ei (by
    rintro (a | ⟨m, k⟩) hv
    · exact ⟨Sum.inl a, rfl⟩
    · exact ⟨Sum.inr (⟨m, mem_image.mpr ⟨(m, k), mem_toRight.mpr hv, rfl⟩⟩, k), rfl⟩)
  rw [← hPQ, eval₂Hom_rename] at hP
  rw [← hPQ]
  have hQ : Q = 0 := by
    apply h s
    rw [map_zero, ← hP]
    congr 2
    funext i
    rcases i with i | i <;> rfl
  rw [hQ, map_zero]

variable {K L : Type} [Field K] [CharZero K] [NormedField L]
    {l q m M J : ℕ} [hp : Fact l.Prime] [NormedAlgebra ℚ_[l] L]
    {j : K →+* L} {I : Type} {G : I → Type} {N : I → Set (K × K)}
    {t : Data l q I G} {u : Fin m → Index q G N}
variable {T : Tags N G} {d : Pair l j T J} {𝕜 : Type} [Field 𝕜] [Algebra (ZMod l) 𝕜]
variable (g : Grid t j u M J) (a : Model t d) (gp : g.par = a.par)

section Frames

variable {A B' : Type} (e : A → Key g) (inj : Function.Injective e) (mv : A → V d → A)
  (hmv : ∀ k v, e (mv k v) = II169.move g a gp (e k) v)

/-- The linear forms of a block change on a set of keys stable under the block moves. -/
def linP (B : ℕ → Mat d (O 𝕜)) (k : A) : MvPolynomial A (O 𝕜) :=
  ∑ v, MvPolynomial.C (B (II169.lev g.columns (e k)) (II169.idx g a gp (e k)) v) * X (mv k v)

include hmv in
omit [Algebra (ZMod l) 𝕜] in
theorem linP_eval (B : ℕ → Mat d (O 𝕜)) (y : Key g → E 𝕜) (k : A) :
    eval₂Hom (inc 𝕜) (y ∘ e) (linP g a gp e mv B k) =
      changeV g a gp (fun n => (B n).map (inc 𝕜)) y (e k) := by
  simp only [linP, changeV, map_sum, map_mul, eval₂Hom_C, eval₂Hom_X', Function.comp_apply, hmv,
    Matrix.map_apply]

include hmv inj in
omit [Algebra (ZMod l) 𝕜] in
theorem linP_inv (B D : ℕ → Mat d (O 𝕜)) (inv : ∀ n, B n * D n = 1) (k : A) :
    bind₁ (linP g a gp e mv D) (linP g a gp e mv B k) = X k := by
  let φ : O 𝕜 →+* MvPolynomial A (O 𝕜) := MvPolynomial.C
  let X' : Key g → MvPolynomial A (O 𝕜) := Function.extend e X 0
  have em : ∀ k, X' (e k) = X k := fun k => inj.extend_apply _ _ k
  have h1 : ∀ (D : ℕ → Mat d (O 𝕜)) k, linP g a gp e mv D k =
      changeV g a gp (fun n => (D n).map φ) X' (e k) := by
    intro D k
    simp only [linP, changeV, ← hmv, em, Matrix.map_apply]
    rfl
  have h2 : bind₁ (linP g a gp e mv D) (linP g a gp e mv B k) =
      changeV g a gp (fun n => (B n).map φ) (changeV g a gp (fun n => (D n).map φ) X') (e k) := by
    conv_lhs => rw [linP]
    conv_rhs => rw [changeV]
    rw [map_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [map_mul, bind₁_C_right, bind₁_X_right, h1, hmv]
    rfl
  rw [h2, II169.inverse g a gp _ _ (fun n => ?_)]
  · exact em k
  · have hh := congrArg φ.mapMatrix (inv n)
    rw [map_mul, map_one] at hh
    exact hh

include hmv inj in
omit [Algebra (ZMod l) 𝕜] in
/-- A block change of the variable coordinates preserves joint independence. -/
theorem inj_frame (B D : ℕ → Mat d (O 𝕜)) (inv : ∀ n, B n * D n = 1) (y : Key g → E 𝕜)
    (z : B' → E 𝕜) (h : Function.Injective (eval₂Hom (inc 𝕜) (Sum.elim (y ∘ e) z))) :
    Function.Injective (eval₂Hom (inc 𝕜)
      (Sum.elim (changeV g a gp (fun n => (B n).map (inc 𝕜)) y ∘ e) z)) :=
  inj_change_left (inc 𝕜) _ (y ∘ e) z (linP g a gp e mv D) (linP g a gp e mv B)
    (fun k => (linP_eval g a gp e mv hmv B y k).symm) (linP_inv g a gp e inj mv hmv B D inv) h

end Frames

variable (r : LocalRows 𝕜 g.columns.dim) (rep : Represents g a gp r)
    (w : Setup 𝕜 q) [CharP 𝕜 l] [CharP (O 𝕜) l] [IsAlgClosed 𝕜] [Algebra.IsAlgebraic (ZMod l) 𝕜]
variable {M' : Type} {r' : ℕ}

set_option maxHeartbeats 1000000 in
include rep in
/-- Joint genericity of the raw scalar coordinates of level zero of a variable rectangle and the
level-zero coordinates of the constant system. -/
theorem joint_layer_zero (loc : Local21 t w.world) (cop : Nat.Coprime q l)
    (co : Coherent w.a.pos a) (unitq : (q : 𝕜) ≠ 0)
    (m' : M' → ℕ) (minj : Function.Injective m') (mq : ∀ i, ¬ q ∣ m' i)
    (mc : ∀ i, (m' i : 𝕜) ≠ 0) (ca cb : Fin r' → 𝕜) (ha : ∀ j, ca j ≠ 0) (hb : ∀ j, cb j ≠ 0)
    (Y : M' × Fin r' → PowerSeries 𝕜)
    (sol : ∀ i, inc 𝕜 (cfree w m' i) + rows l (inc 𝕜 ∘ fun i => w.world.c (ca i.2))
      (inc 𝕜 ∘ fun i => w.world.c (cb i.2)) (inc 𝕜 ∘ fun _ => 1) cpar
        (w.a.τ ∘ fun i => ps 𝕜 (Y i)) i = ps 𝕜 (Y i)) :
    Function.Injective (eval₂Hom (inc 𝕜)
      (Sum.elim (fun k : {k // level0 g.columns k} => rawScalar g.columns w k.val)
        (fun i => ps 𝕜 (Y i)))) := by
  -- finitely many constant sites
  apply inj_of_finite_sites
  intro s0
  have sol' : ∀ i : s0 × Fin r', inc 𝕜 (cfree w (fun i : s0 => m' i.val) i) +
      rows l (inc 𝕜 ∘ fun i : s0 × Fin r' => w.world.c (ca i.2))
      (inc 𝕜 ∘ fun i => w.world.c (cb i.2)) (inc 𝕜 ∘ fun _ => 1) cpar
        (w.a.τ ∘ fun i => ps 𝕜 (Y (i.1.val, i.2))) i = ps 𝕜 (Y (i.1.val, i.2)) := by
    intro i
    rw [← sol (i.1.val, i.2)]
    have e : (cpar i).elim 0 (w.a.τ ∘ fun i : s0 × Fin r' => ps 𝕜 (Y (i.1.val, i.2))) =
        (cpar (i.1.val, i.2)).elim 0 (w.a.τ ∘ fun i => ps 𝕜 (Y i)) := by
      unfold cpar
      by_cases h0 : 0 < i.2.val
      · simp only [h0, dite_true, Option.elim_some, Function.comp_apply]
      · simp only [h0, dite_false, Option.elim_none]
    simp only [rows, e]
    rfl
  -- the coordinates adapted to the matrix of the block
  obtain ⟨η, li, inv, tw⟩ := II164.moore (l := l) d.P d.p d.p0 d.unit (redCoeffs l j 𝕜)
  have inv' : IsUnit (II168.basis d w η) := inv.map w.world.c.mapMatrix
  have tw' (i k) : ∑ v, II168.basis d w η i v * II168.mat d w v k = (II168.basis d w η i k) ^ l := by
    simpa only [II168.basis, II168.mat, II166.U, Matrix.of_apply, map_sum, map_mul, map_pow] using
      congrArg w.world.c (tw i k)
  have hv := anyGeneric w loc (bs g) (ms g) d.q0 (uniqueRoot g)
    (fun z => g.validSite z.1 z.2) η li _ (mixPos g a gp w η co)
    (mixSol g a gp r rep w η co tw') (mixDen g a gp r rep w η loc cop inv' tw')
  have H1 := joint_zero_generic w t loc unitq (fun z : Root g × Fin d.P.natDegree => (bs g z.1).1)
    (fun z => ms g z.1) (fun z => g.validSite z.1.1 z.1.2) (fun i : s0 => m' i.val)
    (fun i k h => Subtype.ext (minj h)) (fun i => mq _) (fun i => mc _) ca cb ha hb _ hv
    (forcing w (bs g) (ms g) t η)
    (fun i => by
      have e := mixed_eq_rows (inc 𝕜) l
        (fun z : Root g × Fin d.P.natDegree => weightAt w.world (ms g z.1) (t.A (bs g z.1).1))
        (fun z => weightAt w.world (ms g z.1) (t.B (bs g z.1).1))
        (fun z => weightAt w.world (ms g z.1) (t.D (bs g z.1).1)) _
        (w.a.τ ∘ II168.mix ((basis d w η).map (inc 𝕜)) (baseX g a gp w)) i
      exact (congrArg (fun z => inc 𝕜 (forcing w (bs g) (ms g) t η i) + z) e.symm).trans
        (mixSol g a gp r rep w η co tw' i))
    (fun i => Y (i.1.val, i.2)) sol'
  -- back to the coordinates of the chains
  have invM := (Matrix.isUnit_iff_isUnit_det _).mp inv'
  let B0 := II168.basis d w η
  let W (Q : Matrix (Fin d.P.natDegree) (Fin d.P.natDegree) (O 𝕜)) :
      Plane g d → MvPolynomial (Plane g d) (O 𝕜) :=
    II168.mix (Q.map (MvPolynomial.C : O 𝕜 →+* MvPolynomial (Plane g d) (O 𝕜))) X
  have H2 : Function.Injective (eval₂Hom (inc 𝕜) (Sum.elim (baseX g a gp w)
      (fun i : s0 × Fin r' => ps 𝕜 (Y (i.1.val, i.2))))) := by
    refine inj_change_left (inc 𝕜) _ (II168.mix (B0.map (inc 𝕜)) (baseX g a gp w)) _ (W B0)
      (W B0⁻¹) (fun k => ?_) (fun k => ?_) H1
    · have mul : (B0⁻¹).map (inc 𝕜) * B0.map (inc 𝕜) = 1 :=
        (map_mul (inc 𝕜).mapMatrix B0⁻¹ B0).symm.trans
          (by rw [Matrix.nonsing_inv_mul _ invM, map_one])
      conv_lhs => rw [← mixCancel mul (baseX g a gp w)]
      simp [W, II168.mix]
    · have mul : (B0⁻¹).map (MvPolynomial.C : O 𝕜 →+* MvPolynomial (Plane g d) (O 𝕜)) *
          B0.map MvPolynomial.C = 1 :=
        (map_mul (MvPolynomial.C : O 𝕜 →+* MvPolynomial (Plane g d) (O 𝕜)).mapMatrix B0⁻¹ B0).symm.trans
          (by rw [Matrix.nonsing_inv_mul _ invM, map_one])
      simpa [W, II168.mix] using congrFun (mixCancel mul (X : Plane g d → MvPolynomial _ (O 𝕜))) k
  -- the raw level-zero scalar coordinates
  let s := g.columns
  choose e he using fun k : {k // level0 g.columns k} =>
    anchorCovers g a gp (s.index k.val.val).1 k.val.property
  have back (k : {k // level0 g.columns k}) :
      s.index.symm ⟨anchor g a gp (e k), ⟨0, (g.layout _).2.1⟩⟩ = k.val.val := by
    apply s.index.injective
    rw [Equiv.apply_symm_apply]
    apply Sigma.ext (he k)
    have aux {a b : ℕ} (i : Fin a) (j : Fin b) (h : a = b) (v : i.val = j.val) :
        HEq i j := by subst b; exact heq_of_eq (Fin.ext v)
    apply aux
    · exact congrArg s.len (he k)
    · exact Eq.symm k.property
  have hinj : Function.Injective e := by
    intro i j h
    apply Subtype.ext
    apply Subtype.ext
    rw [← back i, ← back j, h]
  refine inj_of_comp (inc 𝕜) (Sum.map e id) (hinj.sumMap Function.injective_id) _ _ ?_ H2
  rintro (k | k)
  · exact congrArg (point s w.world) (back k)
  · rfl

omit [CharP 𝕜 l] [CharP (O 𝕜) l] [IsAlgClosed 𝕜] [Algebra.IsAlgebraic (ZMod l) 𝕜] in
/-- The same in the coordinates of a Moore frame. -/
theorem joint_layer_frame (f : II169.Frame d w) {B' : Type} (z : B' → E 𝕜)
    (h : Function.Injective (eval₂Hom (inc 𝕜)
      (Sum.elim (fun k : {k // level0 g.columns k} => rawScalar g.columns w k.val) z))) :
    Function.Injective (eval₂Hom (inc 𝕜)
      (Sum.elim (fun k : {k // level0 g.columns k} => II169.Z g a gp f 0 k.val.val) z)) := by
  rw [II169.Zzero]
  refine inj_frame g a gp (fun k : {k // level0 g.columns k} => k.val.val)
    (Subtype.val_injective.comp Subtype.val_injective)
    (fun k v => ⟨⟨II169.move g a gp k.val.val v, (order_move g a gp k.val.val v).trans k.val.property⟩,
      (lev_move g a gp k.val.val v).trans k.property⟩) (fun _ _ => rfl) f.B f.D f.inv
    (point g.columns w.world) z h

omit [CharP 𝕜 l] [CharP (O 𝕜) l] [IsAlgClosed 𝕜] [Algebra.IsAlgebraic (ZMod l) 𝕜] in
/-- Joint independence of the frame coordinates of all levels gives that of the raw ones. -/
theorem joint_finish (f : II169.Frame d w) {B' : Type} (z : B' → E 𝕜)
    (h : Function.Injective (eval₂Hom (inc 𝕜)
      (Sum.elim (fun k : II150.Scalar g.columns => II169.Z g a gp f 0 k.val) z))) :
    Function.Injective (eval₂Hom (inc 𝕜)
      (Sum.elim (fun k : II150.Scalar g.columns => point g.columns w.world k.val) z)) := by
  rw [II169.Zzero] at h
  have H := inj_frame g a gp (fun k : II150.Scalar g.columns => k.val) Subtype.val_injective
    (fun k v => ⟨II169.move g a gp k.val v, (order_move g a gp k.val v).trans k.property⟩)
    (fun _ _ => rfl) f.D f.B f.rev (blend g a gp f (point g.columns w.world)) z h
  have ei (n) : (f.D n).map w.world.inc * (f.B n).map w.world.inc = 1 := by
    have hh := congrArg w.world.inc.mapMatrix (f.rev n)
    rw [map_mul, map_one] at hh
    exact hh
  have e : changeV g a gp (fun n => (f.D n).map (inc 𝕜)) (blend g a gp f (point g.columns w.world)) =
      point g.columns w.world := II169.inverse g a gp _ _ ei _
  rw [e] at H
  exact H

end CandidateII.Mixed
