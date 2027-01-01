import CandidateII.Mixed.ConstActual
import Core.Main204

/-!
# Charts: finite families of series written in reduced Witt coordinates (Lemma `mixed:transport`)

A `Chart` for a finite family `Z` of series over `K` consists of finitely many integral series
`y_1, …, y_n`, of polynomials `v_k` over `K` with `Z_k = v_k(x, y)` (the inverse ghost
substitution, composed with the parameter and Hasse changes), and of a finite system over `C(x)`
satisfied by the reductions of the `y_i`.

* `Chart.sum`: the chart of the union of two families, in disjoint coordinates. This is the
  combined substitution of the *Contact* paragraph of Lemma `mixed:transport`: disjoint columns, so
  that surjectivity, degrees and finiteness are those of the two factors.
* `Chart.contact`: the proof of Corollary `norm:return`. If no nonzero polynomial over `C` in `x` and
  the reductions vanishes, every nonzero polynomial over `K` of degree at most `D` in `x` and `Z` has
  order at most `explicitBound q n (a D) ((n+1) b + 2)` at `x = 0`.
-/

set_option autoImplicit false

noncomputable section
namespace CandidateII.Mixed

open II105 II150 II151 II156 MvPolynomial

/-! ### Renaming the coordinates -/

theorem germ_rename {F J J' : Type} [Field F] (Y : J' → PowerSeries F) (f : J → J')
    (P : MvPolynomial (Option J) F) :
    germ Y (rename (Option.map f) P) = germ (fun i => Y (f i)) P := by
  unfold germ
  rw [aeval_rename]
  congr 2
  funext o
  cases o <;> rfl

theorem rationalize_rename {F J J' : Type} [Field F] (f : J → J') (P : MvPolynomial (Option J) F) :
    rationalize (rename (Option.map f) P) = rename f (rationalize P) := by
  unfold rationalize
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [rename_C, aeval_C, aeval_C]
    exact (rename_C f (algebraMap F (RatFunc F) a)).symm
  | add P Q hP hQ => simp only [map_add, hP, hQ]
  | mul_X P o hP =>
    rw [map_mul, map_mul, map_mul, map_mul, hP, rename_X, aeval_X, aeval_X]
    congr 1
    cases o with
    | none => exact (rename_C f _).symm
    | some i => exact (rename_X f i).symm

theorem int_rename {F : Type} [Field F] {n₁ n : ℕ} (f : Fin n₁ → Fin n)
    (p₁ : Fin n₁ → MvPolynomial (Fin n₁) F) (p : Fin n → MvPolynomial (Fin n) F)
    (h : ∀ i, p (f i) = rename f (p₁ i)) {x : MvPolynomial (Fin n₁) F}
    (hx : IsIntegral (II161.out p₁) x) : IsIntegral (II161.out p) (rename f x) := by
  have hle : (II161.out p₁).map (rename (R := F) f) ≤ II161.out p := by
    unfold II161.out
    rw [AlgHom.map_adjoin]
    refine Algebra.adjoin_mono ?_
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    exact ⟨f i, h i⟩
  obtain ⟨P, hm, hP⟩ := hx
  let g : II161.out p₁ →ₐ[F] II161.out p :=
    ((rename (R := F) f).comp (II161.out p₁).val).codRestrict (II161.out p)
      fun y => hle ⟨y.val, y.2, rfl⟩
  refine ⟨P.map g.toRingHom, hm.map _, ?_⟩
  have h2 := congrArg (rename (R := F) f) hP
  rw [map_zero] at h2
  rw [Polynomial.eval₂_map, ← h2]
  exact (Polynomial.hom_eval₂ P (algebraMap (II161.out p₁) _) (rename (R := F) f).toRingHom x).symm

/-- Two functions on the two parts of `Fin (n₁ + n₂)`. -/
def glue {α : Type} {n₁ n₂ : ℕ} (f : Fin n₁ → α) (g : Fin n₂ → α) (i : Fin (n₁ + n₂)) : α :=
  Fin.addCases f g i

theorem glue_left {α : Type} {n₁ n₂ : ℕ} (f : Fin n₁ → α) (g : Fin n₂ → α) (i : Fin n₁) :
    glue f g (Fin.castAdd n₂ i) = f i := Fin.addCases_left i

theorem glue_right {α : Type} {n₁ n₂ : ℕ} (f : Fin n₁ → α) (g : Fin n₂ → α) (i : Fin n₂) :
    glue f g (Fin.natAdd n₁ i) = g i := Fin.addCases_right i

/-- Two systems of local rows in disjoint coordinates. -/
def joinRows {C : Type} [Field C] {n₁ n₂ : ℕ} (r₁ : LocalRows C n₁) (r₂ : LocalRows C n₂) :
    LocalRows C (n₁ + n₂) :=
  ⟨glue r₁.d r₂.d,
    glue (fun i => rename (Option.map (Fin.castAdd n₂)) (r₁.p i))
      (fun i => rename (Option.map (Fin.natAdd n₁)) (r₂.p i)), fun i => by
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · rw [glue_left]; exact r₁.good i
    · rw [glue_right]; exact r₂.good i⟩

section Chart
variable {K L : Type} [Field K] [CharZero K] [NormedField L] {l : ℕ} [hp : Fact l.Prime]
  [NormedAlgebra ℚ_[l] L] (j : K →+* L) (C : Type) [Field C] [Algebra (ZMod l) C]

variable (l) in
/-- A chart of the family `Z`: integral series `y`, the substitution `v` over `K` of degree at most
`a`, and a finite system over `C(x)` of size `b` for the reductions of `y`. -/
structure Chart (q : ℕ) (hq : q ≠ 0) {ι : Type} (Z : ι → PowerSeries K) (a b : ℕ) where
  n : ℕ
  y : Fin n → PowerSeries (II119.base l j)
  v : ι → TestPoly K n
  agrees : ∀ k, germ (fun i => PowerSeries.map (II119.base l j).subtype (y i)) (v k) = Z k
  reach : ∀ (x : K) (z : ι → K), ∃ o : Option (Fin n) → K, o none = x ∧ ∀ k, eval o (v k) = z k
  deg : ∀ k, (v k).totalDegree ≤ a
  r : LocalRows C n
  bound : ∀ i, (r.d i).natDegree ≤ b ∧ (r.p i).totalDegree ≤ b
  eq : ∀ i, algebraMap (Polynomial C) (PowerSeries C) (r.d i) * PowerSeries.map (resC (l := l) j C) (y i) =
    germ (fun k => PowerSeries.expand q hq (PowerSeries.map (resC (l := l) j C) (y k))) (r.p i)
  int : ∀ k, IsIntegral (II161.out r.coords) (X k : MvPolynomial (Fin n) (RatFunc C))

variable {j C} {q : ℕ} {hq : q ≠ 0} {a b : ℕ}

/-- The combined substitution of two families in disjoint coordinates. -/
def Chart.sum {ι₁ ι₂ : Type} {Z₁ : ι₁ → PowerSeries K} {Z₂ : ι₂ → PowerSeries K}
    (c₁ : Chart l j C q hq Z₁ a b) (c₂ : Chart l j C q hq Z₂ a b) :
    Chart l j C q hq (Sum.elim Z₁ Z₂) a b where
  n := c₁.n + c₂.n
  y := glue c₁.y c₂.y
  v := Sum.elim (fun k => rename (Option.map (Fin.castAdd c₂.n)) (c₁.v k))
    (fun k => rename (Option.map (Fin.natAdd c₁.n)) (c₂.v k))
  agrees := by
    rintro (k | k)
    · rw [Sum.elim_inl, Sum.elim_inl, germ_rename]
      simp only [glue_left]
      exact c₁.agrees k
    · rw [Sum.elim_inr, Sum.elim_inr, germ_rename]
      simp only [glue_right]
      exact c₂.agrees k
  reach := by
    intro x z
    obtain ⟨o₁, h₁, e₁⟩ := c₁.reach x (fun k => z (Sum.inl k))
    obtain ⟨o₂, h₂, e₂⟩ := c₂.reach x (fun k => z (Sum.inr k))
    refine ⟨fun o => o.elim x (glue (fun i => o₁ (some i)) (fun i => o₂ (some i))), rfl, ?_⟩
    rintro (k | k)
    · rw [Sum.elim_inl, eval_rename, ← e₁ k]
      congr 2
      funext o
      cases o with
      | none => exact h₁.symm
      | some i =>
        change glue (fun i => o₁ (some i)) (fun i => o₂ (some i)) (Fin.castAdd c₂.n i) = _
        rw [glue_left]
    · rw [Sum.elim_inr, eval_rename, ← e₂ k]
      congr 2
      funext o
      cases o with
      | none => exact h₂.symm
      | some i =>
        change glue (fun i => o₁ (some i)) (fun i => o₂ (some i)) (Fin.natAdd c₁.n i) = _
        rw [glue_right]
  deg := by
    rintro (k | k)
    · exact (totalDegree_rename_le _ _).trans (c₁.deg k)
    · exact (totalDegree_rename_le _ _).trans (c₂.deg k)
  r := joinRows c₁.r c₂.r
  bound := by
    intro i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simp only [joinRows, glue_left]
      exact ⟨(c₁.bound i).1, (totalDegree_rename_le _ _).trans (c₁.bound i).2⟩
    · simp only [joinRows, glue_right]
      exact ⟨(c₂.bound i).1, (totalDegree_rename_le _ _).trans (c₂.bound i).2⟩
  eq := by
    intro i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simp only [joinRows, glue_left, germ_rename]
      exact c₁.eq i
    · simp only [joinRows, glue_right, germ_rename]
      exact c₂.eq i
  int := by
    intro k
    refine Fin.addCases (fun i => ?_) (fun i => ?_) k
    · have h := int_rename (Fin.castAdd c₂.n) c₁.r.coords (joinRows c₁.r c₂.r).coords (fun i => by
        simp only [joinRows, LocalRows.coords, glue_left, rationalize_rename, map_mul, rename_C])
        (c₁.int i)
      rwa [rename_X] at h
    · have h := int_rename (Fin.natAdd c₁.n) c₂.r.coords (joinRows c₁.r c₂.r).coords (fun i => by
        simp only [joinRows, LocalRows.coords, glue_right, rationalize_rename, map_mul, rename_C])
        (c₂.int i)
      rwa [rename_X] at h

namespace Chart
variable {ι : Type} {Z : ι → PowerSeries K} (c : Chart l j C q hq Z a b)

theorem pos [Nonempty ι] : 0 < c.n := by
  by_contra h
  have h0 : c.n = 0 := by omega
  have e : IsEmpty (Fin c.n) := ⟨fun i => absurd i.isLt (by omega)⟩
  obtain ⟨o₁, h₁, e₁⟩ := c.reach 0 (fun _ => 0)
  obtain ⟨o₂, h₂, e₂⟩ := c.reach 0 (fun _ => 1)
  have : o₁ = o₂ := by
    funext o
    cases o with
    | none => rw [h₁, h₂]
    | some i => exact e.elim i
  have k := Classical.arbitrary ι
  exact zero_ne_one ((e₁ k).symm.trans ((congrArg (fun o => eval o (c.v k)) this).trans (e₂ k)))

/-- The substitution on polynomials in `x` and the family. -/
def pull : MvPolynomial (Option ι) K →ₐ[K] TestPoly K c.n :=
  bind₁ (fun o => o.elim (X none) c.v)

theorem pull_germ (P : MvPolynomial (Option ι) K) :
    germ (fun i => PowerSeries.map (II119.base l j).subtype (c.y i)) (c.pull P) = germ Z P := by
  unfold germ pull
  rw [aeval_bind₁]
  congr 2
  funext o
  cases o with
  | none => exact aeval_X _ _
  | some k => exact c.agrees k

theorem pull_injective : Function.Injective c.pull := by
  intro P Q e
  apply MvPolynomial.funext
  intro x
  obtain ⟨o, ho, h⟩ := c.reach (x none) (fun k => x (some k))
  have f (P : MvPolynomial (Option ι) K) : eval o (c.pull P) = eval x P := by
    change aeval o (c.pull P) = aeval x P
    rw [pull, aeval_bind₁]
    congr 2
    funext i
    cases i with
    | none => exact (eval_X _).trans ho
    | some k => exact h k
  rw [← f, ← f Q, e]

theorem pull_degree (ha : 1 ≤ a) {D : ℕ} (P : MvPolynomial (Option ι) K) (h : P.totalDegree ≤ D) :
    (c.pull P).totalDegree ≤ a * D := by
  refine II153.bindDegree _ (fun o => ?_) P h
  cases o with
  | none => exact (totalDegree_X _).trans_le ha
  | some k => exact c.deg k

theorem finite_system : II108.FiniteSystem q c.n ((c.n + 1) * b + 2)
    (fun i => PowerSeries.map (resC (l := l) j C) (c.y i)) (c.r.sys b).den (c.r.sys b).num :=
  c.r.finite b _ hq c.bound c.eq (II161.finite c.r.coords c.int)

variable [CharP C l] [IsAlgClosed C] [IsAlgClosure ℚ_[l] L]

/-- **The contact step** (proof of Corollary `norm:return`) for a chart. -/
theorem contact (hq2 : 2 ≤ q) (unitq : (q : C) ≠ 0) (hn : 0 < c.n) (ha : 1 ≤ a)
    (spread : ∀ Q : TestPoly C c.n, Q ≠ 0 →
      germ (fun i => PowerSeries.map (resC (l := l) j C) (c.y i)) Q ≠ 0)
    {D : ℕ} (hD : 2 ≤ D) (P : MvPolynomial (Option ι) K) (nz : P ≠ 0) (deg : P.totalDegree ≤ D) :
    ∃ v ≤ explicitBound q c.n (a * D) ((c.n + 1) * b + 2), PowerSeries.coeff v (germ Z P) ≠ 0 := by
  have nz' : c.pull P ≠ 0 := fun h => nz (c.pull_injective (h.trans (map_zero c.pull).symm))
  obtain ⟨R, ρ, ring, f, inc, red⟩ := place l C j
  obtain ⟨e, U, en, eU, nU, dU⟩ := II151.normalize j R ρ ring (c.pull P) nz'
  let Y := fun i => PowerSeries.map f (c.y i)
  have hY : PowerSeries.map R.subtype ∘ Y =
      fun i => PowerSeries.map (II119.base l j).subtype (c.y i) := by
    funext i
    rw [← inc, PowerSeries.map_comp]
    rfl
  have hY2 : PowerSeries.map ρ ∘ Y = fun i => PowerSeries.map (resC (l := l) j C) (c.y i) := by
    funext i
    unfold resC
    rw [← red, PowerSeries.map_comp]
    rfl
  obtain ⟨v, hv, h⟩ := II204.provider q c.n (a * D) ((c.n + 1) * b + 2) _ _ _ hq2 unitq hn
    (hD.trans (Nat.le_mul_of_pos_left _ ha)) (Nat.le_add_left _ _) spread c.finite_system
    (MvPolynomial.map ρ U) nU (dU.trans (c.pull_degree ha P deg))
  refine ⟨v, hv, fun h0 => h ?_⟩
  have e1 := compat R.subtype Y U
  have e2 := compat ρ Y U
  rw [hY, eU] at e1
  rw [hY2] at e2
  have e3 : germ (fun i => PowerSeries.map (II119.base l j).subtype (c.y i))
      (MvPolynomial.C e * c.pull P) = PowerSeries.C e * germ Z P := by
    rw [← c.pull_germ P]
    unfold germ
    rw [map_mul, aeval_C]
    rfl
  have e4 := congrArg (PowerSeries.coeff v) (e1.trans e3)
  rw [PowerSeries.coeff_map, PowerSeries.coeff_C_mul, h0, mul_zero] at e4
  have e5 : PowerSeries.coeff v (aeval (fun o : Option (Fin c.n) => o.elim PowerSeries.X Y) U) = 0 :=
    Subtype.ext e4
  rw [← e2, PowerSeries.coeff_map, e5, map_zero]

end Chart
end Chart

end CandidateII.Mixed
