import CandidateII.Joint.ScalarDensity
import CandidateII.Mixed.WireValue
import CandidateII.Mixed.JointActual

/-!
# A first scalar dependence (Article II, Lemma 5.9, `mixed:reduction`)

Printed statement. "Suppose that the scalar coordinates of `X` are algebraically dependent over `Ω`.
Then there are an additive polynomial `P ≠ 0` over `Ω` in the scalar variables of level zero, with a
nonzero linear term, and `λ ∈ Ω^×`, `μ ∈ Ω` such that `P(X) ∈ Ω` and
`P(LY) = λ (σP)(Y) + μ (σP)(Y)^ℓ`. The same holds for the constant system alone."

* `joint_zero_dependence`: the case of a dependence of level zero.
* `scalar_dependence`: the lemma for the joint system, a dependence on any Witt levels.
* `actual_dependence`: the lemma at the reduced Witt coordinates of the given series, at all constant sites.
* `actual_dependence_on`: the same for the sites of a set `B` closed under `m ↦ d m`; `P` uses sites of `B` only.

The constant system alone is `CandidateII.Mixed.const_reduction`. The conclusion is
`II168.Relation`: `P = Σ R_i(Y_i)` with additive `R_i`, one of them with `R_i.coeff 1 ≠ 0`.

Difference: the set of constant sites is any countable set and the relation uses finitely many of
them; the text fixes a finite completed set. The hypothesis on the weights is `a, b ≠ 0` modulo `ℓ`
(`Long.NonzeroWeights`), as in the printed proof; none of (K1)-(K3) is used. No external input.
-/

set_option autoImplicit false

noncomputable section
namespace CandidateII.Joint

open II105 II106 II107 II108 II119 II150 II151 II153 II155 II156 II161 II164 II166 II154 II159 II162 II157
open II168 II169 Finset MvPolynomial CandidateII.Mixed
open CandidateII.Joint.Long (NonzeroWeights)
open scoped Classical

section Linear
variable {Ω E : Type} [Field Ω] [Field E] {l : ℕ} [hp : Fact l.Prime] [CharP Ω l] [Infinite Ω]

/-- An additive polynomial over `Ω` is additive on finite sums in an extension. -/
theorem additive_sum (l : ℕ) [Fact l.Prime] [CharP Ω l] (ι : Ω →+* E) {P : Polynomial Ω}
    (h : ∀ x y, P.eval (x + y) = P.eval x + P.eval y) {A : Type} (s : Finset A) (v : A → E) :
    P.eval₂ ι (∑ k ∈ s, v k) = ∑ k ∈ s, P.eval₂ ι (v k) :=
  map_sum (AddMonoidHom.mk' (fun x => P.eval₂ ι x) (additive_ext l ι h)) v s

/-- The relation (`mixed:add`) is transported by an invertible change of variables with constant
coefficients. -/
theorem relation_linear {J J' : Type} [Fintype J] [Fintype J'] (ι : Ω →+* E) (σ : Ω ≃+* Ω)
    (S : J' → J → Ω) (fix : ∀ i k, σ (S i k) = S i k)
    (onto : ∀ c : J' → Ω, ∃ y : J → Ω, ∀ i, ∑ k, S i k * y k = c i)
    (x : J → E) (f : (J → Ω) → J → Ω) (f' : (J' → Ω) → J' → Ω)
    (comm : ∀ y i, f' (fun i => ∑ k, S i k * y k) i = ∑ k, S i k * f y k)
    (h : II168.Relation l ι σ (fun i => ∑ k, ι (S i k) * x k) f') : II168.Relation l ι σ x f := by
  obtain ⟨R, add, ⟨i0, hi0⟩, ⟨b, hb⟩, lam, mu, lam0, law⟩ := h
  let R' : J → Polynomial Ω := fun k => ∑ i, (R i).comp (Polynomial.C (S i k) * Polynomial.X)
  have ev : ∀ {F : Type} [Field F] (κ : Ω →+* F) (y : J → F),
      ∑ k, (R' k).eval₂ κ (y k) = ∑ i, (R i).eval₂ κ (∑ k, κ (S i k) * y k) := by
    intro F _ κ y
    simp only [R', Polynomial.eval₂_finsetSum, Polynomial.eval₂_comp, Polynomial.eval₂_mul,
      Polynomial.eval₂_C, Polynomial.eval₂_X]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => (additive_sum l κ (add i) _ _).symm
  have evΩ : ∀ y : J → Ω, ∑ k, (R' k).eval (y k) = ∑ i, (R i).eval (∑ k, S i k * y k) :=
    fun y => ev (RingHom.id Ω) y
  have evσ : ∀ y : J → Ω, ∑ k, ((R' k).map σ.toRingHom).eval (y k) =
      ∑ i, ((R i).map σ.toRingHom).eval (∑ k, S i k * y k) := by
    intro y
    simp only [Polynomial.eval_map]
    rw [ev σ.toRingHom y]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [show σ.toRingHom (S i k) = S i k from fix i k]
  refine ⟨R', ?_, ?_, ⟨b, ?_⟩, lam, mu, lam0, ?_⟩
  · intro k y z
    simp only [R', Polynomial.eval_finsetSum, Polynomial.eval_comp, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_add, add i]
  · by_contra no
    push Not at no
    obtain ⟨y, hy⟩ := onto (Pi.single i0 1)
    apply hi0
    have h1 : ∀ k, ∑ i, (R i).coeff 1 * S i k = 0 := by
      intro k
      rw [← no k, Polynomial.finsetSum_coeff]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Polynomial.comp_C_mul_X_coeff, pow_one]
    calc (R i0).coeff 1 = ∑ i, (R i).coeff 1 * (Pi.single i0 1 : J' → Ω) i := by
          rw [Finset.sum_eq_single i0 (fun i _ h => by rw [Pi.single_eq_of_ne h, mul_zero])
            (fun h => absurd (Finset.mem_univ _) h), Pi.single_eq_same, mul_one]
      _ = ∑ i, ∑ k, (R i).coeff 1 * S i k * y k := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← hy i, Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ => (mul_assoc _ _ _).symm
      _ = ∑ k, (∑ i, (R i).coeff 1 * S i k) * y k := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun k _ => (Finset.sum_mul _ _ _).symm
      _ = 0 := Finset.sum_eq_zero fun k _ => by rw [h1 k, zero_mul]
  · rw [ev ι x]
    exact hb
  · intro y
    rw [evσ]
    refine (evΩ _).trans ((Finset.sum_congr rfl fun i _ => ?_).trans
      (law fun i => ∑ k, S i k * y k))
    rw [comm]

/-- The matrix of a change of the parameter coordinates, the identity on `B`. -/
def mixRow {J B : Type} {v n : ℕ} (Q : Matrix (Fin v) (Fin v) Ω) :
    ((J × Fin v) × Fin n) ⊕ B → ((J × Fin v) × Fin n) ⊕ B → Ω
  | Sum.inl z, Sum.inl z' => if z.1.1 = z'.1.1 ∧ z.2 = z'.2 then Q z.1.2 z'.1.2 else 0
  | Sum.inr i, Sum.inr i' => if i = i' then 1 else 0
  | Sum.inl _, Sum.inr _ => 0
  | Sum.inr _, Sum.inl _ => 0

omit [CharP Ω l] [Infinite Ω] hp in
theorem mixRow_sum {J B F : Type} [Fintype J] [Fintype B] [Field F] {v n : ℕ}
    (Q : Matrix (Fin v) (Fin v) Ω) (κ : Ω →+* F) (y : ((J × Fin v) × Fin n) ⊕ B → F)
    (i : ((J × Fin v) × Fin n) ⊕ B) :
    ∑ k, κ (mixRow Q i k) * y k =
      Sum.elim (II168.mix (Q.map κ) (y ∘ Sum.inl)) (y ∘ Sum.inr) i := by
  rw [Fintype.sum_sum_type]
  rcases i with z | i
  · have h2 : ∑ k : B, κ (mixRow Q (Sum.inl z) (Sum.inr k)) * y (Sum.inr k) = 0 :=
      Finset.sum_eq_zero fun k _ => by
        change κ 0 * _ = 0
        rw [map_zero, zero_mul]
    rw [h2, add_zero, Sum.elim_inl]
    unfold II168.mix
    symm
    refine Finset.sum_bij_ne_zero (fun k _ _ => ((z.1.1, k), z.2)) (fun _ _ _ => Finset.mem_univ _)
      (fun k _ _ k' _ _ h => (Prod.ext_iff.mp (Prod.ext_iff.mp h).1).2) ?_ ?_
    · rintro ⟨⟨b, k⟩, c⟩ - h
      by_cases hz : z.1.1 = b ∧ z.2 = c
      · obtain ⟨rfl, rfl⟩ := hz
        refine ⟨k, Finset.mem_univ _, ?_, rfl⟩
        have e : mixRow (B := B) Q (Sum.inl z) (Sum.inl ((z.1.1, k), z.2)) = Q z.1.2 k :=
          ite_eq_left ⟨rfl, rfl⟩
        rw [e] at h
        exact h
      · refine absurd ?_ h
        have e : mixRow (B := B) Q (Sum.inl z) (Sum.inl ((b, k), c)) = 0 := ite_eq_right hz
        rw [e, map_zero, zero_mul]
    · intro k _ _
      have e : mixRow (B := B) Q (Sum.inl z) (Sum.inl ((z.1.1, k), z.2)) = Q z.1.2 k :=
        ite_eq_left ⟨rfl, rfl⟩
      rw [e]
      rfl
  · have h1 : ∑ k : (J × Fin v) × Fin n, κ (mixRow Q (Sum.inr i) (Sum.inl k)) * y (Sum.inl k) = 0 :=
      Finset.sum_eq_zero fun k _ => by
        change κ 0 * _ = 0
        rw [map_zero, zero_mul]
    rw [h1, zero_add, Sum.elim_inr, Finset.sum_eq_single i]
    · change κ (ite (i = i) 1 0) * _ = _
      rw [ite_eq_left rfl, map_one, one_mul]
      rfl
    · intro k _ hk
      change κ (ite (i = k) 1 0) * _ = _
      rw [ite_eq_right (Ne.symm hk), map_zero, zero_mul]
    · exact fun h => absurd (Finset.mem_univ _) h

end Linear

section Sites
variable {l : ℕ} [Fact l.Prime] {𝕜 M' : Type} [Field 𝕜] {r' : ℕ}

/-- The constant system on a set `B` of sites that contains the site `d m` for each of its sites `m` and each
letter `d`. -/
def restrictWeights (S : ConstWeights l 𝕜 M' r') (B : Set M') : ConstWeights l 𝕜 B r' where
  a := S.a
  b := S.b
  D := S.D
  c := S.c
  child d m := if h : S.child d m.val ∈ B then ⟨S.child d m.val, h⟩ else m
  a0 := S.a0
  b0 := S.b0

theorem lop_restrict {R : Type} [CommRing R] (S : ConstWeights l 𝕜 M' r') {B : Set M'}
    (closed : ∀ m ∈ B, ∀ d ∈ S.D, S.child d m ∈ B) (κ : 𝕜 →+* R) (Y : M' × Fin r' → WittVector l R)
    (i : B × Fin r') :
    Lop (restrictWeights S B) κ (fun k => Y (k.1.val, k.2)) i = Lop S κ Y (i.1.val, i.2) := by
  have h1 (d : ℕ) (hd : d ∈ S.D) : ((restrictWeights S B).child d i.1).val = S.child d i.1.val := by
    simp only [restrictWeights, dite_eq_left (closed i.1.val i.1.property d hd)]
  have h2 : (cpar i).elim 0 (fun k => Y (k.1.val, k.2)) = (cpar (i.1.val, i.2)).elim 0 Y := by
    unfold cpar
    by_cases h : 0 < i.2.val
    · simp only [dite_eq_left h, Option.elim]
    · simp only [dite_eq_right h, Option.elim]
  unfold Lop
  rw [h2]
  congr 3
  refine Finset.sum_congr rfl fun d hd => ?_
  change WittVector.map κ (S.c i.2 d) * Y (((restrictWeights S B).child d i.1).val, i.2) = _
  rw [h1 d hd]

end Sites

variable {K L : Type} [Field K] [CharZero K] [NormedField L]
    {l q m M J : ℕ} [hp : Fact l.Prime] [NormedAlgebra ℚ_[l] L]
    {j : K →+* L} {I : Type} {G : I → Type} {N : I → Set (K × K)}
    {t : Data l q I G} {u : Fin m → Index q G N}
variable {T : Tags N G} {d : Pair l j T J} {𝕜 : Type} [Field 𝕜] [Algebra (ZMod l) 𝕜]
variable (g : Grid t j u M J) (a : Model t d) (gp : g.par = a.par)
    (r : LocalRows 𝕜 g.columns.dim) (rep : Represents g a gp r)
variable [CharP 𝕜 l] {M' : Type} {r' : ℕ}

/-- The level-zero rows of `L` at a finite set of constant sites:
`a_j Y_{m,j} + b_j Y_{m,j}^ℓ + Y_{m,j-1}`, `Y_{m,0} = 0`. -/
def constOp (w : Setup 𝕜 q) (S : ConstWeights l 𝕜 M' r') (s : Finset M') (y : s × Fin r' → O 𝕜) :
    s × Fin r' → O 𝕜 :=
  rows l (fun i => w.world.c ((S.a i.2).coeff 0)) (fun i => w.world.c ((S.b i.2).coeff 0))
    (fun _ => 1) cpar y

/-- The level-zero rows of the scalar part of the joint operator `L`. -/
def jointOp (w : Setup 𝕜 q) (S : ConstWeights l 𝕜 M' r') (s : Finset M')
    (y : Plane g d ⊕ (s × Fin r') → O 𝕜) : Plane g d ⊕ (s × Fin r') → O 𝕜 :=
  Sum.elim (planeOp g w (y ∘ Sum.inl)) (constOp w S s (y ∘ Sum.inr))

/-- The scalar coordinates of level zero of the joint tuple, at a finite set of constant sites. -/
def jointZero (w : Setup 𝕜 q) (Y : M' × Fin r' → PowerSeries 𝕜) (s : Finset M') :
    Plane g d ⊕ (s × Fin r') → E 𝕜 :=
  Sum.elim (baseX g a gp w) (fun i => ps 𝕜 (Y (i.1.val, i.2)))

variable [CharP (O 𝕜) l] [IsAlgClosed 𝕜] (w : Setup 𝕜 q) (S : ConstWeights l 𝕜 M' r')

include rep in
set_option maxHeartbeats 2000000 in
/-- **Lemma 5.9 (`mixed:reduction`), a dependence among the scalar coordinates of level zero.** -/
theorem joint_zero_dependence (test : NonzeroWeights 𝕜 t) (co : Coherent w.a.pos a) (m' : M' → ℕ)
    (Y : M' × Fin r' → PowerSeries 𝕜)
    (sol : ∀ i, inc 𝕜 (cfree w m' i) + rows l (inc 𝕜 ∘ fun i => w.world.c ((S.a i.2).coeff 0))
      (inc 𝕜 ∘ fun i => w.world.c ((S.b i.2).coeff 0)) (inc 𝕜 ∘ fun _ => 1) cpar
        (w.a.τ ∘ fun i => ps 𝕜 (Y i)) i = ps 𝕜 (Y i))
    (s : Finset M') (dep : ¬ Function.Injective (eval₂Hom (inc 𝕜) (jointZero g a gp w Y s))) :
    II168.Relation l (inc 𝕜) w.σ (jointZero g a gp w Y s) (jointOp g w S s) := by
  obtain ⟨η, -, inv, tw⟩ := II164.moore (l := l) d.P d.p d.p0 d.unit (redCoeffs l j 𝕜)
  have inv' : IsUnit (II168.basis d w η) := inv.map w.world.c.mapMatrix
  have tw' (i k) : ∑ v, II168.basis d w η i v * II168.mat d w v k =
      (II168.basis d w η i k) ^ l := by
    simpa only [II168.basis, II168.mat, II166.U, Matrix.of_apply, map_sum, map_mul, map_pow] using
      congrArg w.world.c (tw i k)
  let Q := II168.basis d w η
  have invQ : IsUnit Q.det := (Matrix.isUnit_iff_isUnit_det Q).mp inv'
  let ys : s × Fin r' → E 𝕜 := fun i => ps 𝕜 (Y (i.1.val, i.2))
  let x1 : Plane g d ⊕ (s × Fin r') → E 𝕜 :=
    Sum.elim (II168.mix (Q.map (inc 𝕜)) (baseX g a gp w)) ys
  -- the dependence in the coordinates adapted to the matrix of the block
  have dep1 : ¬ Function.Injective (eval₂Hom (inc 𝕜) x1) := by
    intro H1
    apply dep
    let W (Q : Matrix (Fin d.P.natDegree) (Fin d.P.natDegree) (O 𝕜)) :
        Plane g d → MvPolynomial (Plane g d) (O 𝕜) :=
      II168.mix (Q.map (MvPolynomial.C : O 𝕜 →+* MvPolynomial (Plane g d) (O 𝕜))) X
    refine inj_change_left (inc 𝕜) _ (II168.mix (Q.map (inc 𝕜)) (baseX g a gp w)) _ (W Q)
      (W Q⁻¹) (fun k => ?_) (fun k => ?_) H1
    · have mul : (Q⁻¹).map (inc 𝕜) * Q.map (inc 𝕜) = 1 :=
        (map_mul (inc 𝕜).mapMatrix Q⁻¹ Q).symm.trans
          (by rw [Matrix.nonsing_inv_mul _ invQ, map_one])
      conv_lhs => rw [← mixCancel mul (baseX g a gp w)]
      simp [W, II168.mix]
    · have mul : (Q⁻¹).map (MvPolynomial.C : O 𝕜 →+* MvPolynomial (Plane g d) (O 𝕜)) *
          Q.map MvPolynomial.C = 1 :=
        (map_mul (MvPolynomial.C : O 𝕜 →+* MvPolynomial (Plane g d) (O 𝕜)).mapMatrix Q⁻¹ Q).symm.trans
          (by rw [Matrix.nonsing_inv_mul _ invQ, map_one])
      simpa [W, II168.mix] using congrFun (mixCancel mul (X : Plane g d → MvPolynomial _ (O 𝕜))) k
  rw [injective_iff_map_eq_zero] at dep1
  push Not at dep1
  obtain ⟨P, hP, P0⟩ := dep1
  let A : Plane g d ⊕ (s × Fin r') → O 𝕜 := Sum.elim (fun i => Wt g w t.A i.1.1)
    (fun i => w.world.c ((S.a i.2).coeff 0))
  let B : Plane g d ⊕ (s × Fin r') → O 𝕜 := Sum.elim (fun i => Wt g w t.B i.1.1)
    (fun i => w.world.c ((S.b i.2).coeff 0))
  let D : Plane g d ⊕ (s × Fin r') → O 𝕜 := Sum.elim (fun i => Wt g w t.D i.1.1) (fun _ => 1)
  let U : Plane g d ⊕ (s × Fin r') → O 𝕜 := Sum.elim (forcing w (bs g) (ms g) t η)
    (cfree w fun i : s => m' i.val)
  have cn : ∀ {c : 𝕜}, c ≠ 0 → w.world.c c ≠ 0 := fun h => (map_ne_zero w.world.c).mpr h
  have hA : ∀ i, A i ≠ 0 := by
    rintro (i | i)
    · exact (plane_weight_ne g w test i.1.1).1
    · exact cn (S.a0 _)
  have hB : ∀ i, B i ≠ 0 := by
    rintro (i | i)
    · exact (plane_weight_ne g w test i.1.1).2
    · exact cn (S.b0 _)
  have solx : ∀ i, inc 𝕜 (U i) + rows l (inc 𝕜 ∘ A) (inc 𝕜 ∘ B) (inc 𝕜 ∘ D) jpar (w.a.τ ∘ x1) i =
      x1 i := by
    rintro (i | i)
    · rw [rows_inl]
      have e := mixed_eq_rows (inc 𝕜) l
        (fun z : Root g × Fin d.P.natDegree => weightAt w.world (ms g z.1) (t.A (bs g z.1).1))
        (fun z => weightAt w.world (ms g z.1) (t.B (bs g z.1).1))
        (fun z => weightAt w.world (ms g z.1) (t.D (bs g z.1).1)) _
        (w.a.τ ∘ II168.mix ((basis d w η).map (inc 𝕜)) (baseX g a gp w)) i
      exact (congrArg (fun z => inc 𝕜 (forcing w (bs g) (ms g) t η i) + z) e.symm).trans
        (mixSol g a gp r rep w η co tw' i)
    · rw [rows_inr]
      exact level_zero_restrict w S m' Y sol s i
  have rel := relation_of_dependence (l := l) (inc 𝕜) w.σ w.a.τ (fun z => (w.comm z).symm) A B D
    jpar jpos (fun i j h => by have := jpar_pos i j h; omega) hA hB x1 U solx ⟨P, P0, hP⟩
  -- back to the coordinates of the blocks
  have sum1 (y : Plane g d ⊕ (s × Fin r') → O 𝕜) (i) : ∑ k, mixRow Q i k * y k =
      Sum.elim (II168.mix Q (y ∘ Sum.inl)) (y ∘ Sum.inr) i := mixRow_sum Q (RingHom.id _) y i
  refine relation_linear (l := l) (inc 𝕜) w.σ (mixRow Q) ?_ ?_ _ (jointOp g w S s)
    (rows l A B D jpar) ?_ ?_
  · rintro (z | i) (z' | i')
    · simp only [mixRow]
      split_ifs
      · exact w.world.fix _
      · exact map_zero _
    · exact map_zero _
    · exact map_zero _
    · simp only [mixRow]
      split_ifs
      · exact map_one _
      · exact map_zero _
  · intro c
    refine ⟨Sum.elim (II168.mix Q⁻¹ (c ∘ Sum.inl)) (c ∘ Sum.inr), fun i => ?_⟩
    rw [sum1, Sum.elim_comp_inl, Sum.elim_comp_inr, mixCancel (Matrix.mul_nonsing_inv Q invQ)]
    rcases i with i | i <;> rfl
  · intro y i
    rw [sum1, show (fun i => ∑ k, mixRow Q i k * y k) =
      Sum.elim (II168.mix Q (y ∘ Sum.inl)) (y ∘ Sum.inr) from funext (sum1 y)]
    rcases i with i | i
    · rw [rows_inl, Sum.elim_comp_inl, Sum.elim_inl]
      have h1 : II168.mix Q (planeOp g w (y ∘ Sum.inl)) i =
          II168.lines l (Wt g w t.A ∘ Prod.fst) (Wt g w t.B ∘ Prod.fst) (Wt g w t.D ∘ Prod.fst) _
            (II168.mix Q (y ∘ Sum.inl)) i := congrFun (twist _ _ _ Q _ tw' _) i
      exact (lines_eq_rows l _ _ _ _ _ i).symm.trans h1.symm
    · rw [rows_inr, Sum.elim_comp_inr, Sum.elim_inr]
      rfl
  · convert rel using 1
    funext i
    rw [mixRow_sum]
    rcases i with i | i <;> rfl

variable [Algebra.IsAlgebraic (ZMod l) 𝕜] {w} {S}

omit [CharP 𝕜 l] [CharP (O 𝕜) l] [IsAlgClosed 𝕜] [Algebra.IsAlgebraic (ZMod l) 𝕜] in
/-- From the scalar columns to the scalar keys of level zero. -/
theorem raw_of_plane {B' : Type} (z : B' → E 𝕜)
    (h : Function.Injective (eval₂Hom (inc 𝕜) (Sum.elim (baseX g a gp w) z))) :
    Function.Injective (eval₂Hom (inc 𝕜)
      (Sum.elim (fun k : {k // level0 g.columns k} => rawScalar g.columns w k.val) z)) := by
  let s := g.columns
  choose e he using fun k : {k // level0 g.columns k} =>
    anchorCovers g a gp (s.index k.val.val).1 k.val.property
  have back (k : {k // level0 g.columns k}) :
      s.index.symm ⟨anchor g a gp (e k), ⟨0, (g.layout _).2.1⟩⟩ = k.val.val := by
    apply s.index.injective
    rw [Equiv.apply_symm_apply]
    exact sigma_fin_ext (he k) _ _ k.property.symm
  have hinj : Function.Injective e := by
    intro i j h
    apply Subtype.ext
    apply Subtype.ext
    rw [← back i, ← back j, h]
  refine inj_of_comp (inc 𝕜) (Sum.map e id) (hinj.sumMap Function.injective_id) _ _ ?_ h
  rintro (k | k)
  · exact congrArg (point s w.world) (back k)
  · rfl

omit [Algebra.IsAlgebraic (ZMod l) 𝕜] in
theorem scalar_band (f : II169.Frame d w) (cop : Nat.Coprime q l) (test : NonzeroWeights 𝕜 t)
    (k : II150.Scalar g.columns) (hk : 0 < vrk g k) :
    Band (inc 𝕜) w.σ l (hom g a gp r rep w) (planeProj g a gp)
      (fun x (k : II150.Scalar g.columns) => II169.Z g a gp f x k.val) (vrk g) k := by
  have hk2 : II169.lev g.columns k.val ≠ 0 := fun e => hk.ne' ((vrk_eq_zero g).mpr e)
  have ne := Long.II169.weight_ne g w test k.val
  refine ⟨band g a gp f k.val, readOut g a gp f k.val, II169.weight g w t.A k.val,
    II169.weight g w t.B k.val, ne.1, ne.2, fun x => ?_,
    fun x y hy => Long.II169.pure g a gp r rep w f k.val k.property cop test x y hy,
    fun x => ⟨fun i hi hik => ?_, ?_⟩⟩
  · have h0 := bandNull g a gp f k.val (Nat.pos_of_ne_zero hk2) x
    funext z
    exact congrFun h0 (anchor g a gp z)
  · have n : i.val ≠ k.val := fun h => hik (Subtype.ext h)
    have h := Zpure g a gp f k.val x i.val (ht_le g hk2 hi)
    rw [ite_eq_right n, add_zero] at h
    exact h
  · have h := Zpure g a gp f k.val x k.val le_rfl
    rw [ite_eq_left rfl] at h
    exact h

variable (f : II169.Frame d w) (X : M' × Fin r' → WittVector l (E 𝕜)) (ut : M' → WittVector l (O 𝕜))

omit [IsAlgClosed 𝕜] [Algebra.IsAlgebraic (ZMod l) 𝕜] in
set_option maxHeartbeats 1000000 in
theorem scalar_motion (test : NonzeroWeights 𝕜 t) (co : Coherent w.a.pos a)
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
      (map_ne_zero w.σ.symm).mpr (Long.II169.weight_ne g w test k.val).2, ?_⟩
    have H := low_poly g a gp f X k (low_pos g k hk) P
    convert H using 1
    funext x
    exact motion_alg l (hP x.1)
  · obtain ⟨a', b', hb, H⟩ := const_motion w S X ut eq k hk
    exact ⟨a', b', hb, polyIn_pull (Z := Zc X) (Z' := ZJ g a gp f X)
      (f := fun x => w.a.τ.symm (Zc X (Fc w S x) k) - inc 𝕜 a' * Zc X x k -
        inc 𝕜 b' * Zc X x k ^ l) Prod.snd Sum.inr (fun k hk => hk) (fun _ _ => rfl) H⟩

omit [Algebra.IsAlgebraic (ZMod l) 𝕜] in
include rep in
set_option maxHeartbeats 1000000 in
/-- Independence of the scalar coordinates of level zero implies that of all scalar coordinates. This
is the part of the proof of Lemma 5.9 that excludes a last variable of positive level. -/
theorem scalar_frame [Countable M'] (cop : Nat.Coprime q l) (test : NonzeroWeights 𝕜 t)
    (co : Coherent w.a.pos a) (Y : M' × Fin r' → PowerSeries 𝕜)
    (hY : ∀ i, (X i).coeff 0 = ps 𝕜 (Y i))
    (eq : ∀ i, X i = WittVector.map (inc 𝕜) (cvec ut i) +
      WittVector.map w.a.τ.toRingHom (Lop S ((inc 𝕜).comp w.world.c) X i))
    (zero : Function.Injective (eval₂Hom (inc 𝕜)
      (Sum.elim (fun k : {k // level0 g.columns k} => II169.Z g a gp f 0 k.val.val)
        (fun i => ps 𝕜 (Y i))))) :
    Function.Injective (eval₂Hom (inc 𝕜) (ZJ g a gp f X 0)) :=
  graded_generic (inc 𝕜) w.σ w.a.τ (fun z => (w.comm z).symm) (ZJ g a gp f X)
    ((hom g a gp r rep w).prodMap (Fc w S)) (jrk g) (joint_shift0 g a gp f X)
    (joint_motion0 g a gp r rep f X ut co eq) (joint_shift g a gp f X)
    (scalar_motion g a gp r rep f X ut test co eq) (sumPi (planeProj g a gp) cproj)
    (sum_dense (plane_dense g a gp r rep w cop test) (const_dense w S))
    (fun k hk => by
      rcases k with k | k
      · exact band_left (F' := Fc w S) (π' := cproj) (Z' := Zc X) (rk' := grk)
          (scalar_band g a gp r rep f cop test k hk)
      · have h0 : Band (inc 𝕜) w.σ l (Fc w S) cproj (Zc X) grk k := const_band w S X k hk
        exact band_right (F := hom g a gp r rep w) (π := planeProj g a gp)
          (Z := fun x (k : II150.Scalar g.columns) => II169.Z g a gp f x k.val) (rk := vrk g) h0)
    (fun H hH P h => scalar_total g a gp f X H hH P h)
    (joint_level_zero g a gp f X Y hY zero)

omit [Algebra.IsAlgebraic (ZMod l) 𝕜] in
include rep in
set_option maxHeartbeats 1000000 in
/-- **Article II, Lemma 5.9 (`mixed:reduction`) for the joint system.** `g` is a completed rectangle
of the variable blocks, `X` a solution of the constant system on the sites `m' i`. If the scalar
coordinates of the joint tuple, on all Witt levels, are algebraically dependent over `Ω`, there is a
relation `P(X) ∈ Ω` among those of level zero, `P` additive over `Ω` with a nonzero linear term, and
`P(LY) = λ (σP)(Y) + μ (σP)(Y)^ℓ` with `λ ≠ 0`. The condition on the variable weights is `a, b ≠ 0`. -/
theorem scalar_dependence [Countable M'] (cop : Nat.Coprime q l) (test : NonzeroWeights 𝕜 t)
    (co : Coherent w.a.pos a) (m' : M' → ℕ) (hu : ∀ i, (ut i).coeff 0 = thetaO w (m' i))
    (Y : M' × Fin r' → PowerSeries 𝕜) (hY : ∀ i, (X i).coeff 0 = ps 𝕜 (Y i))
    (eq : ∀ i, X i = WittVector.map (inc 𝕜) (cvec ut i) +
      WittVector.map w.a.τ.toRingHom (Lop S ((inc 𝕜).comp w.world.c) X i))
    (dep : ¬ Function.Injective (eval₂Hom (inc 𝕜)
      (Sum.elim (fun k : II150.Scalar g.columns => point g.columns w.world k.val)
        (fun k : CKey M' r' => (X k.1).coeff k.2)))) :
    ∃ s : Finset M', II168.Relation l (inc 𝕜) w.σ (jointZero g a gp w Y s) (jointOp g w S s) := by
  by_contra no
  push Not at no
  apply dep
  obtain ⟨f⟩ := frame w d
  have sol0 := const_level_zero w S m' X ut hu Y hY eq
  have h0 : Function.Injective (eval₂Hom (inc 𝕜) (Sum.elim (baseX g a gp w) fun i => ps 𝕜 (Y i))) :=
    inj_of_finite_sites _ _ _ fun s => by
      by_contra h
      exact no s (joint_zero_dependence g a gp r rep w S test co m' Y sol0 s h)
  have h1 := scalar_frame g a gp r rep f X ut cop test co Y hY eq
    (joint_layer_frame g a gp w f _ (raw_of_plane g a gp _ h0))
  have Z0 : Zc X 0 = fun k : CKey M' r' => (X k.1).coeff k.2 := by
    funext k
    rw [Zc, Pi.zero_apply, map_zero, add_zero]
  have e : ZJ g a gp f X 0 = Sum.elim (fun k : II150.Scalar g.columns => II169.Z g a gp f 0 k.val)
      (fun k : CKey M' r' => (X k.1).coeff k.2) := by
    rw [← Z0]
    rfl
  rw [e] at h1
  exact joint_finish g a gp w f _ h1

omit [Algebra.IsAlgebraic (ZMod l) 𝕜] in
include rep in
/-- **Lemma 5.9 at the actual tuple.** `Es` is any list of constant equations; the constant sites are
all `m` prime to `ℓ` and not divisible by `q`, and the constant coordinates are the reduced Witt
coordinates of the divided differences `W_{[i]}(x^m)`. -/
theorem actual_dependence (cop : Nat.Coprime q l) (test : NonzeroWeights 𝕜 t)
    (co : Coherent w.a.pos a) (hq : 2 ≤ q) (Es : Fin r' → ConstEq l q)
    (dep : ¬ Function.Injective (eval₂Hom (inc 𝕜)
      (Sum.elim (fun k : II150.Scalar g.columns => point g.columns w.world k.val)
        (fun k : CKey (CSite l q) r' => (constTuple j hq Es w k.1).coeff k.2)))) :
    ∃ s : Finset (CSite l q), II168.Relation l (inc 𝕜) w.σ
      (jointZero g a gp w (fun k => PowerSeries.map (resC j 𝕜)
        (PowerSeries.expand k.1.val k.1.2.1 (Ser j hq Es k.2))) s)
      (jointOp g w (actualWeights j Es 𝕜) s) :=
  scalar_dependence g a gp r rep (constTuple j hq Es w) (thetaW w) cop test co
    (fun m : CSite l q => m.val) (thetaW_zero w) _ (fun _ => wittRed_zero j w _)
    (constTuple_eq j hq Es w) dep

omit [Algebra.IsAlgebraic (ZMod l) 𝕜] in
include rep in
/-- **Lemma 5.9 at the actual tuple, for the constant sites in a set `B`.** `B` contains `d m` for each of its sites `m`
and each letter `d` of the constant equations. The dependence is among the scalar coordinates of the variable
blocks and the constant coordinates at the sites of `B`, and `P` uses sites of `B` only.

Difference: for a finite system of the text, `B` can be the closure of its set of sites under `m ↦ d m`. The text
truncates instead: it asks for the site `d m` only up to one Witt level less, and has `P` in the variables of the
truncated system. Here the sites of `P` are in `B`. -/
theorem actual_dependence_on (cop : Nat.Coprime q l) (test : NonzeroWeights 𝕜 t)
    (co : Coherent w.a.pos a) (hq : 2 ≤ q) (Es : Fin r' → ConstEq l q) (B : Set (CSite l q))
    (closed : ∀ m ∈ B, ∀ d ∈ allLetters Es, chSite l q d m ∈ B)
    (dep : ¬ Function.Injective (eval₂Hom (inc 𝕜)
      (Sum.elim (fun k : II150.Scalar g.columns => point g.columns w.world k.val)
        (fun k : CKey B r' => (constTuple j hq Es w (k.1.1.val, k.1.2)).coeff k.2)))) :
    ∃ s : Finset B, II168.Relation l (inc 𝕜) w.σ
      (jointZero g a gp w (fun k : B × Fin r' => PowerSeries.map (resC j 𝕜)
        (PowerSeries.expand k.1.val.val k.1.val.2.1 (Ser j hq Es k.2))) s)
      (jointOp g w (restrictWeights (actualWeights j Es 𝕜) B) s) :=
  scalar_dependence g a gp r rep (fun k : B × Fin r' => constTuple j hq Es w (k.1.val, k.2))
    (fun m => thetaW w m.val) cop test co
    (fun m => m.val.val) (fun m => thetaW_zero w m.val) _ (fun _ => wittRed_zero j w _)
    (fun i => (constTuple_eq j hq Es w (i.1.val, i.2)).trans (congrArg
      (fun y => WittVector.map (inc 𝕜) (cvec (thetaW w) (i.1.val, i.2)) + WittVector.map w.a.τ.toRingHom y)
      (lop_restrict (actualWeights j Es 𝕜) closed _ (constTuple j hq Es w) i).symm)) dep

end CandidateII.Joint
