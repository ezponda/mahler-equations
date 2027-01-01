import CandidateII.Mixed.ConstZeroGeneric
import CandidateII.Mixed.Gluing
import Core.ScalarPoint168

/-!
# Joint genericity at level zero (Article II, Lemma `mixed:gluing`, first two paragraphs)

The joint level-zero system has the variable coordinates `J × Fin n` (a chain `j` with weights
`Ā(x^m)`, `B̄(x^m)`, `D̄(x^m)` of one block at one variable site) and the constant coordinates
`M × Fin r`. Its rows are the rows of both systems side by side.

`joint_zero_generic`: if the variable coordinates alone are independent over `Ω` (Lemma
`norm:scalargen`, stable `II168.anyGeneric`), the joint coordinates are. A joint dependence gives
the relation of Lemma 5.9; if one family does not occur in it, it contradicts the genericity of the
other; if both occur, the lowest terms of the last components give `σ f / f = γ Ā^e`, which (K1)
excludes.
-/

set_option autoImplicit false

noncomputable section
namespace CandidateII.Mixed

open Polynomial II131 II140 II150 II155 II106

/-- The lowest term of a last component: `t a^e = λ σ t` with `t ≠ 0`, `e > 0`. -/
theorem low_term {Ω : Type} [Field Ω] {l : ℕ} [hp : Fact l.Prime] [CharP Ω l] [Infinite Ω]
    {Q : Polynomial Ω} (aQ : AdditiveEval Q) (Q0 : Q ≠ 0) (σ : Ω ≃+* Ω) (a b lam mu : Ω)
    (e : Q.comp (block l a b) = (block l lam mu).comp (Q.map σ.toRingHom)) :
    ∃ (z : ℕ) (t : Ω), 0 < z ∧ t ≠ 0 ∧ t * a ^ z = lam * σ t := by
  let z := Q.support.min' (support_nonempty.mpr Q0)
  have hz : z ∈ Q.support := Finset.min'_mem _ _
  have nz := mem_support_iff.mp hz
  have pos : 0 < z := by
    rcases Nat.eq_zero_or_pos z with h | h
    · rw [h] at nz
      exact absurd (additive_coeff_zero aQ) nz
    · exact h
  have low (j : ℕ) (hj : j < z) : Q.coeff j = 0 := by
    by_contra h
    exact hj.not_ge (Finset.min'_le _ _ (mem_support_iff.mpr h))
  have h := II140.first (p := l) Q 0 σ a b 0 lam mu aQ (by simpa using e) z pos low
  rw [coeff_zero, zero_mul, add_zero] at h
  exact ⟨z, _, pos, nz, h⟩

/-- A nonzero additive combination of independent elements is not in the base. -/
theorem no_additive_value {K Ω E : Type} [Fintype K] [Field Ω] [Infinite Ω] [Field E] (ι : Ω →+* E)
    (x : K → E) (inj : Function.Injective (MvPolynomial.eval₂Hom ι x)) (R : K → Polynomial Ω)
    (add : ∀ i, AdditiveEval (R i)) (nz : ∃ i, R i ≠ 0) (s : Ω)
    (hs : ∑ i, (R i).eval₂ ι (x i) = ι s) : False := by
  classical
  obtain ⟨i, hi⟩ := nz
  let P : MvPolynomial K Ω :=
    ∑ k, (R k).eval₂ MvPolynomial.C (MvPolynomial.X k) - MvPolynomial.C s
  have hP : P = 0 := by
    apply inj
    rw [map_zero]
    simp only [P, map_sub, map_sum, MvPolynomial.eval₂Hom_C]
    rw [← hs, sub_eq_zero]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hom_eval₂, MvPolynomial.eval₂Hom_X']
    congr 1
    ext c
    simp
  have ev : ∀ t, (R i).eval t = s := by
    intro t
    have h := congrArg (MvPolynomial.eval (Pi.single i t : K → Ω)) hP
    simp only [P, map_sub, map_sum, MvPolynomial.eval_C, map_zero] at h
    have hk : ∀ k, MvPolynomial.eval (Pi.single i t : K → Ω)
        ((R k).eval₂ MvPolynomial.C (MvPolynomial.X k)) =
        (R k).eval ((Pi.single i t : K → Ω) k) := by
      intro k
      rw [hom_eval₂, MvPolynomial.eval_X, eval]
      congr 1
      ext c
      simp
    rw [Finset.sum_congr rfl fun k _ => hk k, Finset.sum_eq_single i] at h
    · rw [Pi.single_eq_same] at h
      exact sub_eq_zero.mp h
    · intro k _ hki
      rw [Pi.single_eq_of_ne hki, additive_zero (add k)]
    · intro h
      exact absurd (Finset.mem_univ i) h
  apply hi
  apply Polynomial.funext
  intro t
  rw [ev t, ← ev 0, additive_zero (add i), eval_zero]

/-- The predecessors in the joint system. -/
def jpar {J M : Type} {n r : ℕ} : (J × Fin n) ⊕ (M × Fin r) → Option ((J × Fin n) ⊕ (M × Fin r)) :=
  Sum.elim (fun i => (cpar i).map Sum.inl) (fun i => (cpar i).map Sum.inr)

/-- The position in the chain. -/
def jpos {J M : Type} {n r : ℕ} : (J × Fin n) ⊕ (M × Fin r) → ℕ :=
  Sum.elim (fun i => i.2.val) (fun i => i.2.val)

theorem jpar_pos {J M : Type} {n r : ℕ} (i j : (J × Fin n) ⊕ (M × Fin r)) (h : jpar i = some j) :
    jpos i = jpos j + 1 := by
  rcases i with i | i <;>
  · obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.mp h
    exact (cpar_some hk).2

theorem jpar_inl {J M : Type} {n r : ℕ} (i j : J × Fin n) :
    jpar (Sum.inl i : (J × Fin n) ⊕ (M × Fin r)) = some (Sum.inl j) ↔ cpar i = some j := by
  simp [jpar]

theorem jpar_inr {J M : Type} {n r : ℕ} (i j : M × Fin r) :
    jpar (Sum.inr i : (J × Fin n) ⊕ (M × Fin r)) = some (Sum.inr j) ↔ cpar i = some j := by
  simp [jpar]

/-- The rows of the joint system are the rows of its two parts. -/
theorem rows_inl {R J M : Type} [CommRing R] {n r l : ℕ} (A B D : (J × Fin n) ⊕ (M × Fin r) → R)
    (y : (J × Fin n) ⊕ (M × Fin r) → R) (i : J × Fin n) :
    rows l A B D jpar y (Sum.inl i) =
      rows l (A ∘ Sum.inl) (B ∘ Sum.inl) (D ∘ Sum.inl) cpar (y ∘ Sum.inl) i := by
  simp only [rows, jpar, Sum.elim_inl, Function.comp_apply]
  cases cpar i <;> rfl

theorem rows_inr {R J M : Type} [CommRing R] {n r l : ℕ} (A B D : (J × Fin n) ⊕ (M × Fin r) → R)
    (y : (J × Fin n) ⊕ (M × Fin r) → R) (i : M × Fin r) :
    rows l A B D jpar y (Sum.inr i) =
      rows l (A ∘ Sum.inr) (B ∘ Sum.inr) (D ∘ Sum.inr) cpar (y ∘ Sum.inr) i := by
  simp only [rows, jpar, Sum.elim_inr, Function.comp_apply]
  cases cpar i <;> rfl

/-- `II168.mixed`, the row of the stable scalar system, is `rows` with the chain predecessor. -/
theorem mixed_eq_rows {Ω E J : Type} [Field Ω] [Field E] (ι : Ω →+* E) (l : ℕ) (A B D : J → Ω)
    (n : ℕ) (y : J × Fin n → E) (i : J × Fin n) :
    II168.mixed ι l A B D n y i =
      rows l (ι ∘ fun i : J × Fin n => A i.1) (ι ∘ fun i : J × Fin n => B i.1)
        (ι ∘ fun i : J × Fin n => D i.1) cpar y i := by
  simp only [II168.mixed, II168.lines, rows, cpar, Function.comp_apply]
  split
  · rfl
  · rw [Option.elim_none, mul_zero]

variable {𝕜 I J M : Type} [Field 𝕜] [IsAlgClosed 𝕜] {G : I → Type} {l q : ℕ}
  [hp : Fact l.Prime] [CharP 𝕜 l] [CharP (O 𝕜) l] [Algebra (ZMod l) 𝕜]
  [Algebra.IsAlgebraic (ZMod l) 𝕜] [Fintype J] [Fintype M] {n r : ℕ}

set_option maxHeartbeats 800000 in
/-- **Lemma `mixed:gluing` at level zero.** `hv` is the genericity of the variable coordinates. -/
theorem joint_zero_generic (w : Setup 𝕜 q) (t : Data l q I G) (loc : Local21 t w.world)
    (unitq : (q : 𝕜) ≠ 0)
    (c : J → I) (mv : J → ℕ) (hmv : ∀ j, valid l q (mv j))
    (m : M → ℕ) (minj : Function.Injective m) (mq : ∀ i, ¬ q ∣ m i) (mc : ∀ i, (m i : 𝕜) ≠ 0)
    (a b : Fin r → 𝕜) (ha : ∀ j, a j ≠ 0) (hb : ∀ j, b j ≠ 0)
    (xv : J × Fin n → E 𝕜) (hv : Function.Injective (MvPolynomial.eval₂Hom (inc 𝕜) xv))
    (u : J × Fin n → O 𝕜)
    (solv : ∀ i, inc 𝕜 (u i) + rows l (inc 𝕜 ∘ fun i => weightAt w.world (mv i.1) (t.A (c i.1)))
      (inc 𝕜 ∘ fun i => weightAt w.world (mv i.1) (t.B (c i.1)))
      (inc 𝕜 ∘ fun i => weightAt w.world (mv i.1) (t.D (c i.1))) cpar (w.a.τ ∘ xv) i = xv i)
    (Y : M × Fin r → PowerSeries 𝕜)
    (sol : ∀ i, inc 𝕜 (cfree w m i) + rows l (inc 𝕜 ∘ fun i => w.world.c (a i.2))
      (inc 𝕜 ∘ fun i => w.world.c (b i.2)) (inc 𝕜 ∘ fun _ => 1) cpar
        (w.a.τ ∘ fun i => ps 𝕜 (Y i)) i = ps 𝕜 (Y i)) :
    Function.Injective (MvPolynomial.eval₂Hom (inc 𝕜)
      (Sum.elim xv (fun i => ps 𝕜 (Y i)) : (J × Fin n) ⊕ (M × Fin r) → E 𝕜)) := by
  classical
  let A : (J × Fin n) ⊕ (M × Fin r) → O 𝕜 := Sum.elim
    (fun i => weightAt w.world (mv i.1) (t.A (c i.1))) (fun i => w.world.c (a i.2))
  let B : (J × Fin n) ⊕ (M × Fin r) → O 𝕜 := Sum.elim
    (fun i => weightAt w.world (mv i.1) (t.B (c i.1))) (fun i => w.world.c (b i.2))
  let D : (J × Fin n) ⊕ (M × Fin r) → O 𝕜 := Sum.elim
    (fun i => weightAt w.world (mv i.1) (t.D (c i.1))) (fun _ => 1)
  let x : (J × Fin n) ⊕ (M × Fin r) → E 𝕜 := Sum.elim xv (fun i => ps 𝕜 (Y i))
  let U : (J × Fin n) ⊕ (M × Fin r) → O 𝕜 := Sum.elim u (cfree w m)
  have cn : ∀ {c : 𝕜}, c ≠ 0 → w.world.c c ≠ 0 := fun h => (map_ne_zero w.world.c).mpr h
  have hA : ∀ i, A i ≠ 0 := by
    rintro (i | i)
    · exact (loc.2.1 _ _ (hmv i.1)).1
    · exact cn (ha _)
  have hB : ∀ i, B i ≠ 0 := by
    rintro (i | i)
    · exact (loc.2.1 _ _ (hmv i.1)).2.1
    · exact cn (hb _)
  have solx : ∀ i, inc 𝕜 (U i) + rows l (inc 𝕜 ∘ A) (inc 𝕜 ∘ B) (inc 𝕜 ∘ D) jpar (w.a.τ ∘ x) i =
      x i := by
    rintro (i | i)
    · rw [rows_inl]
      exact solv i
    · rw [rows_inr]
      exact sol i
  rw [injective_iff_map_eq_zero]
  by_contra hne
  push Not at hne
  obtain ⟨P, hP, P0⟩ := hne
  obtain ⟨R, add, ⟨i, hi⟩, ⟨s, hs⟩, lam, mu, lam0, law⟩ :=
    relation_of_dependence (l := l) (inc 𝕜) w.σ w.a.τ (fun z => (w.comm z).symm) A B D jpar jpos
      (fun i j h => by have := jpar_pos i j h; omega) hA hB x U solx ⟨P, P0, hP⟩
  have hiR : R i ≠ 0 := fun h => hi (by rw [h, coeff_zero])
  have self : ∀ i : (J × Fin n) ⊕ (M × Fin r), jpar i ≠ some i := fun i h => by
    have := jpar_pos i i h
    omega
  have axis := axisPoly w.σ A B D jpar self R add lam mu law
  -- the last nonzero component of a nonzero part
  have last (S : (J × Fin n) ⊕ (M × Fin r) → Prop)
      (hS : ∀ i k, S i → jpar k = some i → S k) (h : ∃ i, S i ∧ R i ≠ 0) :
      ∃ i, S i ∧ R i ≠ 0 ∧
        (R i).comp (block l (A i) (B i)) = (block l lam mu).comp ((R i).map w.σ.toRingHom) := by
    obtain ⟨i0, h0, top⟩ := Finset.exists_max_image (Finset.univ.filter fun i => S i ∧ R i ≠ 0)
      jpos (h.imp fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)
    obtain ⟨s0, r0⟩ := (Finset.mem_filter.mp h0).2
    refine ⟨i0, s0, r0, ?_⟩
    have z : nextComp D jpar R i0 = 0 := by
      rw [nextComp_eq]
      refine Finset.sum_eq_zero fun k hk => ?_
      have hk1 := (Finset.mem_filter.mp hk).2
      have hk0 : R k = 0 := by
        by_contra hne
        have h1 := top k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS _ _ s0 hk1, hne⟩)
        have h2 := jpar_pos _ _ hk1
        omega
      rw [hk0, zero_comp]
    have h1 := axis i0
    rwa [z, add_zero] at h1
  rw [Fintype.sum_sum_type] at hs
  by_cases hc : ∃ i, R (Sum.inr i) ≠ 0
  · by_cases hvR : ∃ i, R (Sum.inl i) ≠ 0
    · -- both families occur
      obtain ⟨i1, ⟨k1, rfl⟩, h1, e1⟩ := last (fun i => ∃ k, i = Sum.inl k)
        (by
          rintro _ k ⟨i, rfl⟩ hk
          rcases k with k | k
          · exact ⟨k, rfl⟩
          · obtain ⟨_, _, h⟩ := Option.map_eq_some_iff.mp hk
            cases h)
        (hvR.elim fun i hi => ⟨_, ⟨i, rfl⟩, hi⟩)
      obtain ⟨i2, ⟨k2, rfl⟩, h2, e2⟩ := last (fun i => ∃ k, i = Sum.inr k)
        (by
          rintro _ k ⟨i, rfl⟩ hk
          rcases k with k | k
          · obtain ⟨_, _, h⟩ := Option.map_eq_some_iff.mp hk
            cases h
          · exact ⟨k, rfl⟩)
        (hc.elim fun i hi => ⟨_, ⟨i, rfl⟩, hi⟩)
      obtain ⟨z, f, zpos, f0, hf⟩ := low_term (l := l) (add _) h1 w.σ _ _ lam mu e1
      obtain ⟨z', g, -, g0, hg⟩ := low_term (l := l) (add _) h2 w.σ _ _ lam mu e2
      change f * weightAt w.world (mv k1.1) (t.A (c k1.1)) ^ z = lam * w.σ f at hf
      change g * w.world.c (a k2.2) ^ z' = lam * w.σ g at hg
      have sg0 : w.σ g ≠ 0 := (map_ne_zero w.σ).mpr g0
      have ca : w.world.c (a k2.2) ≠ 0 := cn (ha _)
      refine gluing_exclusion t w.world loc (hmv k1.1) (i := c k1.1) (f := f / g)
        (div_ne_zero f0 g0) (γ := (a k2.2 ^ z')⁻¹) (inv_ne_zero (pow_ne_zero _ (ha _))) zpos ?_
      change w.σ (f / g) / (f / g) = _
      rw [map_div₀, map_inv₀, map_pow, div_div_eq_mul_div, div_eq_iff f0]
      have e3 : lam * (w.σ f * g * w.world.c (a k2.2) ^ z') =
          lam * (weightAt w.world (mv k1.1) (t.A (c k1.1)) ^ z * f * w.σ g) := by
        linear_combination (-(g * w.world.c (a k2.2) ^ z')) * hf +
          (f * weightAt w.world (mv k1.1) (t.A (c k1.1)) ^ z) * hg
      have e4 := mul_left_cancel₀ lam0 e3
      field_simp
      linear_combination e4
    · -- only constant coordinates occur
      push Not at hvR
      have hs' : ∑ i, (R (Sum.inr i)).eval₂ (inc 𝕜) (ps 𝕜 (Y i)) = inc 𝕜 s := by
        rw [← hs, Finset.sum_eq_zero (s := (Finset.univ : Finset (J × Fin n)))
          fun i _ => by rw [hvR i, eval₂_zero], zero_add]
        rfl
      refine const_relation_false w m a b unitq minj mq mc ha hb (fun i => R (Sum.inr i))
        (fun i => add _) hc lam mu ?_ Y sol s hs'
      intro i
      rw [← axis (Sum.inr i)]
      congr 1
      simp only [nextComp_eq, Finset.sum_filter, Fintype.sum_sum_type]
      rw [Finset.sum_eq_zero (s := (Finset.univ : Finset (J × Fin n))) fun k _ => by
        rw [hvR k, zero_comp, ite_self], zero_add]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [jpar_inr]
      rfl
  · -- only variable coordinates occur
    push Not at hc
    have hs' : ∑ i, (R (Sum.inl i)).eval₂ (inc 𝕜) (xv i) = inc 𝕜 s := by
      rw [← hs, Finset.sum_eq_zero (s := (Finset.univ : Finset (M × Fin r)))
        fun i _ => by rw [hc i, eval₂_zero], add_zero]
      rfl
    refine no_additive_value (inc 𝕜) xv hv (fun i => R (Sum.inl i)) (fun i => add _) ?_ s hs'
    rcases i with i | i
    · exact ⟨i, hiR⟩
    · exact absurd (hc i) hiR

end CandidateII.Mixed
