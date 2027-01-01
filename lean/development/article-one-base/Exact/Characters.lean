import Exact.Seeds
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality

/-! Separating primitive conductors on rows prime to an arbitrary enlarged
alphabet. There is no restriction tying the conductor to the operator. -/
noncomputable section
namespace ArticleI
open DirichletCharacter

structure Label where
  level : ℕ
  positive : 0 < level
  χ : DirichletCharacter K level
  primitive : χ.IsPrimitive
  weight : ℕ

def Label.character (a : Label) : ℕ →* K :=
  a.χ.toMonoidHom.comp (Nat.castRingHom (ZMod a.level)).toMonoidHom

def Label.sequence (a : Label) : ℕ →* K :=
  (Nat.castRingHom K).toMonoidHom ^ a.weight * a.character

def seedSequence : Option Label → ℕ →* K
  | none => impulse
  | some a => a.sequence

theorem labelValue (a : Label) (y : ℕ) :
    a.sequence y = (y:K)^a.weight * a.χ (y : ZMod a.level) := by
  simp [Label.sequence,Label.character]

theorem sameLevel {M : ℕ} [NeZero M] (a b : Label) (ha : a.level ∣ M) (hb : b.level ∣ M)
    (w : a.weight = b.weight) (h : changeLevel ha a.χ = changeLevel hb b.χ) : a = b := by
  have e := congrArg conductor h
  rw [conductor_changeLevel,conductor_changeLevel,(isPrimitive_def _).mp a.primitive,
    (isPrimitive_def _).mp b.primitive] at e
  cases a with
  | mk A hp χ hc k =>
    cases b with
    | mk B hq ψ hd l =>
      change A = B at e
      change k = l at w
      subst B l
      have g : χ = ψ := changeLevel_injective ha h
      subst ψ
      rfl

variable {S : Alphabet} {M : ℕ} [NeZero M]

omit [NeZero M] in
theorem unitIndex (hs : PrimeSet S) (div : ∀ p : S, p.val ∣ M)
    (n : ℕ) (hn : 0 < n) (hu : n.Coprime M) : PrimitiveIndex S n := by
  refine ⟨hn,?_⟩
  intro p
  exact (hs _ p.property).coprime_iff_not_dvd.mp (hu.of_dvd_right (div p)).symm

omit [NeZero M] in
theorem unitValue (a : Label) (h : a.level ∣ M) (n : ℕ) (hu : n.Coprime M) :
    a.sequence n = (n:K)^a.weight * changeLevel h a.χ (n : ZMod M) := by
  rw [labelValue]
  have e := changeLevel_eq_cast_of_dvd' a.χ h (Nat.isCoprime_iff_coprime.mpr hu)
  simp only [Int.cast_natCast] at e
  rw [e]

omit [NeZero M] in
theorem atSuccessor (a : Label) (h : a.level ∣ M) :
    a.sequence (M+1) = ((M+1:ℕ):K)^a.weight := by
  rw [unitValue a h _ (Nat.coprime_self_add_left.mpr (by simp))]
  simp

theorem labelUnique (hs : PrimeSet S) (div : ∀ p : S, p.val ∣ M) (a b : Label)
    (ha : a.level ∣ M) (hb : b.level ∣ M)
    (equal : ∀ y : Indices S, a.sequence y.val = b.sequence y.val) : a = b := by
  have h := equal ⟨M+1,unitIndex hs div _ (by omega) (Nat.coprime_self_add_left.mpr (by simp))⟩
  change a.sequence (M+1) = b.sequence (M+1) at h
  rw [atSuccessor a ha,atSuccessor b hb] at h
  have w : (M+1)^a.weight = (M+1)^b.weight := by exact_mod_cast h
  have pm : 0 < M := Nat.pos_of_ne_zero (NeZero.ne _)
  have he : a.weight = b.weight := (pow_right_strictMono₀ (by omega : 1 < M+1)).injective w
  apply sameLevel a b ha hb he
  ext1 u
  let n := u.val.val + M
  have hn : 0 < n := by unfold n;omega
  have e : (n : ZMod M) = u.val := by simp [n]
  have hu : n.Coprime M := (ZMod.isUnit_iff_coprime _ _).mp (e.symm ▸ u.isUnit)
  have t := equal ⟨n,unitIndex hs div _ hn hu⟩
  change a.sequence n = b.sequence n at t
  rw [unitValue a ha n hu,unitValue b hb n hu,he,e] at t
  exact mul_left_cancel₀ (pow_ne_zero _ (Nat.cast_ne_zero.mpr hn.ne')) t

theorem seedLabels (hs : PrimeSet S) (div : ∀ p : S, p.val ∣ M)
    (a b : Option Label)
    (ha : ∀ x, a = some x → x.level ∣ M) (hb : ∀ x, b = some x → x.level ∣ M)
    (equal : ∀ y : Indices S, seedSequence a y.val = seedSequence b y.val) : a = b := by
  have pm : 0 < M := Nat.pos_of_ne_zero (NeZero.ne _)
  have hz : impulse (M+1) = 0 := by simp [impulse,pm.ne']
  have nz (x : Label) (h : x.level ∣ M) : x.sequence (M+1) ≠ 0 := by
    rw [atSuccessor x h]
    exact pow_ne_zero _ (Nat.cast_ne_zero.mpr (by omega))
  have g : seedSequence a (M+1) = seedSequence b (M+1) :=
    equal ⟨_,unitIndex hs div _ (by omega) (Nat.coprime_self_add_left.mpr (by simp))⟩
  cases a with
  | none =>
    cases b with
    | none => rfl
    | some b => exact (nz b (hb b rfl) (g.symm.trans hz)).elim
  | some a =>
    cases b with
    | none => exact (nz a (ha a rfl) (g.trans hz)).elim
    | some b => exact congrArg some (labelUnique hs div a b (ha a rfl) (hb b rfl) equal)

theorem labelsDiffer {ι : Type} (hs : PrimeSet S) (labels : ι ↪ Option Label) (i j : ι)
    (ne : i ≠ j) : ∃ y : Indices S, seedSequence (labels i) y.val ≠ seedSequence (labels j) y.val := by
  let level (a : Option Label) := a.elim 1 Label.level
  have pos (x : Option Label) : 0 < level x := by
    cases x with
    | none => exact Nat.one_pos
    | some a => exact a.positive
  let B := ∏ p : S, p.val
  let N := B * (level (labels i) * level (labels j))
  have bn : 0 < B := Finset.prod_pos (fun p _ => (hs _ p.property).pos)
  have nz : NeZero N := ⟨(Nat.mul_pos bn (Nat.mul_pos (pos _) (pos _))).ne'⟩
  have div (p : S) : p.val ∣ N :=
    dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem (fun q : S => q.val) (Finset.mem_univ p)) _
  by_contra! h
  apply ne
  apply labels.injective
  apply seedLabels hs div _ _ _ _ h
  · intro x e
    unfold N
    rw [e]
    exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  · intro x e
    unfold N
    rw [e]
    exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _

theorem primitiveFree {ι : Type} [Fintype ι] (hs : PrimeSet S) (labels : ι ↪ Option Label)
    (A : ι → RowRing S)
    (h : ∀ y : Indices S, ∑ i, A i * profile S y (seed (seedSequence (labels i))) = 0) :
    ∀ i, A i = 0 :=
  multiplicativeFree hs _ (labelsDiffer hs labels) A h

theorem primitiveCriterion {ι : Type} [Fintype ι] (hs : PrimeSet S) (labels : ι ↪ Option Label)
    (A : ι → MvPolynomial S K) (P : MvPolynomial S K) :
    (∃ f : Series, PowerSeries.constantCoeff f = 0 ∧
      applyOp S P f = ∑ i, applyOp S (A i) (seed (seedSequence (labels i)))) ↔
      ∀ i, ∃ B : MvPolynomial S K, MvPolynomial.constantCoeff B = 1 ∧ P ∣ B*A i :=
  multiplicativeCriterion hs _ (labelsDiffer hs labels) A P
end ArticleI
