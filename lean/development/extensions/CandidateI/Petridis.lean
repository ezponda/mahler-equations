import Mathlib

/-!
# Linear Petridis lemma

Lemma `thinpet` (A linear Plünnecke inequality) of Article I-R9, used in the
proof of Proposition `thinrank` (rank after compression) for Theorem `thin`.
Printed statement:

> Let `𝒪` be a finite set of pairwise commuting endomorphisms of a
> finite-dimensional vector space `𝒲` over a field, and let `X₀ ≠ 0` be a
> subspace. Let `X ⊂ X₀` be a nonzero subspace minimizing
> `K_* = dim 𝒪X / dim X`. Then `dim 𝒪^l X ≤ K_*^l dim X` for every `l ≥ 0`.

Here `𝒪` is a finite family `B : ι → Module.End 𝕜 W` (repetitions are allowed,
which changes nothing since `𝒪U` is a sum of subspaces), and `W` need not be
finite-dimensional; the printed `X₀` is `Y`. The minimality of `X` is used only
through `K * dim X' ≤ dim 𝒪X'` for `X' ≤ Y`, with `K ≥ 0`. `lower_bound` adds the consequence
`D * (dim Y)^k ≤ (dim 𝒪Y)^k` when `dim 𝒪^k X' ≥ D dim X'` for every nonzero
`X' ⊂ Y`.

The core is the linear analogue of Petridis' inequality (`sum_maps`), the claim
of the printed proof: for endomorphisms `c_i` commuting with every element of
`𝒪`, `dim 𝒪(Σ_i c_i X) ≤ K dim (Σ_i c_i X)`.
-/

set_option autoImplicit false

namespace CandidateI.Petridis

open Module

universe u v w

variable {𝕜 : Type v} {W : Type w} [Field 𝕜] [AddCommGroup W] [Module 𝕜 W] {ι : Type u}

/-- `𝔅U = Σ_{b ∈ 𝔅} b(U)` for a finite family `𝔅 = (B i)`. -/
def act (B : ι → Module.End 𝕜 W) (U : Submodule 𝕜 W) : Submodule 𝕜 W :=
  ⨆ i, U.map (B i)

theorem act_mono (B : ι → Module.End 𝕜 W) {U U' : Submodule 𝕜 W} (h : U ≤ U') :
    act B U ≤ act B U' :=
  iSup_mono fun _ => Submodule.map_mono h

theorem act_sup (B : ι → Module.End 𝕜 W) (U U' : Submodule 𝕜 W) :
    act B (U ⊔ U') = act B U ⊔ act B U' := by
  simp only [act, Submodule.map_sup, iSup_sup_eq]

theorem act_map (B : ι → Module.End 𝕜 W) {c : Module.End 𝕜 W} (comm : ∀ i, Commute (B i) c)
    (U : Submodule 𝕜 W) : act B (U.map c) = (act B U).map c := by
  have e (i : ι) : (U.map c).map (B i) = (U.map (B i)).map c := by
    rw [← Submodule.map_comp, ← Submodule.map_comp, ← Module.End.mul_eq_comp,
      ← Module.End.mul_eq_comp, (comm i).eq]
  simp only [act, e, Submodule.map_iSup]

instance act_finite [Finite ι] (B : ι → Module.End 𝕜 W) (U : Submodule 𝕜 W)
    [FiniteDimensional 𝕜 U] : FiniteDimensional 𝕜 (act B U) := by
  unfold act
  infer_instance

/-- Rank–nullity on a subspace: `dim c(U) + dim (U ∩ ker c) = dim U`. -/
theorem finrank_map_add (c : Module.End 𝕜 W) (U : Submodule 𝕜 W) [FiniteDimensional 𝕜 U] :
    finrank 𝕜 (U.map c) + finrank 𝕜 (U ⊓ LinearMap.ker c : Submodule 𝕜 W) = finrank 𝕜 U := by
  have h := LinearMap.finrank_range_add_finrank_ker (c.domRestrict U)
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict] at h
  rw [← Submodule.map_comap_subtype, Submodule.finrank_map_subtype_eq]
  exact h

/-- One step of the linear Petridis argument: adding `c(X)` to a subspace `Z`
that already satisfies `dim 𝔅Z ≤ K dim Z` preserves this inequality, when `c`
commutes with every element of `𝔅`. -/
theorem step [Finite ι] (B : ι → Module.End 𝕜 W) {c : Module.End 𝕜 W}
    (comm : ∀ i, Commute (B i) c) {Y X Z : Submodule 𝕜 W} [FiniteDimensional 𝕜 X]
    [FiniteDimensional 𝕜 Z] (hXY : X ≤ Y) {K : ℚ} (hK0 : 0 ≤ K)
    (hK : (finrank 𝕜 (act B X) : ℚ) = K * finrank 𝕜 X)
    (min : ∀ X' ≤ Y, K * finrank 𝕜 X' ≤ finrank 𝕜 (act B X'))
    (hZ : (finrank 𝕜 (act B Z) : ℚ) ≤ K * finrank 𝕜 Z) :
    (finrank 𝕜 (act B (Z ⊔ X.map c)) : ℚ) ≤ K * finrank 𝕜 ↥(Z ⊔ X.map c) := by
  let X' : Submodule 𝕜 W := X ⊓ ⨅ i, (act B Z).comap (B i * c)
  let X'' : Submodule 𝕜 W := X ⊓ Z.comap c
  have : FiniteDimensional 𝕜 X' := Submodule.finiteDimensional_of_le inf_le_left
  have : FiniteDimensional 𝕜 X'' := Submodule.finiteDimensional_of_le inf_le_left
  have h1 : X'' ≤ X' := by
    intro x hx
    refine ⟨hx.1, ?_⟩
    rw [SetLike.mem_coe, Submodule.mem_iInf]
    intro i
    rw [Submodule.mem_comap, Module.End.mul_apply]
    exact (le_iSup (fun i => Z.map (B i)) i) (Submodule.mem_map_of_mem hx.2)
  have h2 : Z ⊓ X.map c ≤ X''.map c := by
    rintro y ⟨hyZ, hyX⟩
    obtain ⟨x, hx, rfl⟩ := hyX
    exact Submodule.mem_map_of_mem ⟨hx, hyZ⟩
  have h3 : X ⊓ LinearMap.ker c = X'' ⊓ LinearMap.ker c := by
    apply le_antisymm
    · rintro x ⟨hx, hk⟩
      refine ⟨⟨hx, ?_⟩, hk⟩
      change c x ∈ Z
      rw [LinearMap.mem_ker.mp hk]
      exact Z.zero_mem
    · exact inf_le_inf_right _ inf_le_left
  have h4 : act B (Z ⊔ X.map c) = act B Z ⊔ (act B X).map c := by
    rw [act_sup, act_map B comm]
  have h5 : (act B X').map c ≤ act B Z ⊓ (act B X).map c := by
    refine le_inf ?_ (Submodule.map_mono (act_mono B inf_le_left))
    rw [← act_map B comm]
    refine iSup_le fun i => ?_
    rw [← Submodule.map_comp, ← Module.End.mul_eq_comp, Submodule.map_le_iff_le_comap]
    exact inf_le_right.trans (iInf_le _ i)
  have d1 := Submodule.finrank_sup_add_finrank_inf_eq Z (X.map c)
  have d2 := finrank_map_add c X
  have d3 := finrank_map_add c X''
  rw [h3] at d2
  have d4 : finrank 𝕜 ↥(Z ⊓ X.map c) ≤ finrank 𝕜 ↥(X''.map c) := Submodule.finrank_mono h2
  have d5 : finrank 𝕜 X'' ≤ finrank 𝕜 X' := Submodule.finrank_mono h1
  have e1 := Submodule.finrank_sup_add_finrank_inf_eq (act B Z) ((act B X).map c)
  have e2 := finrank_map_add c (act B X)
  have e3 := finrank_map_add c (act B X')
  have e4 : finrank 𝕜 ↥(act B X' ⊓ LinearMap.ker c) ≤ finrank 𝕜 ↥(act B X ⊓ LinearMap.ker c) :=
    Submodule.finrank_mono (inf_le_inf_right _ (act_mono B inf_le_left))
  have e5 : finrank 𝕜 ↥((act B X').map c) ≤ finrank 𝕜 ↥(act B Z ⊓ (act B X).map c) :=
    Submodule.finrank_mono h5
  have m := min X' (inf_le_left.trans hXY)
  rw [h4]
  qify at d1 d2 d3 d4 d5 e1 e2 e3 e4 e5
  have hb : (finrank 𝕜 Z : ℚ) + finrank 𝕜 X - finrank 𝕜 X' ≤ finrank 𝕜 ↥(Z ⊔ X.map c) := by
    linarith
  have := mul_le_mul_of_nonneg_left hb hK0
  linarith

/-- **Linear Petridis inequality.** For finitely many endomorphisms `c_k`
commuting with every element of `𝔅`, `dim 𝔅(Σ_k c_k X) ≤ K dim (Σ_k c_k X)`. -/
theorem sum_maps [Finite ι] (B : ι → Module.End 𝕜 W) {κ : Type*} [Fintype κ]
    (c : κ → Module.End 𝕜 W) (comm : ∀ k i, Commute (B i) (c k))
    {Y X : Submodule 𝕜 W} [FiniteDimensional 𝕜 X] (hXY : X ≤ Y) {K : ℚ} (hK0 : 0 ≤ K)
    (hK : (finrank 𝕜 (act B X) : ℚ) = K * finrank 𝕜 X)
    (min : ∀ X' ≤ Y, K * finrank 𝕜 X' ≤ finrank 𝕜 (act B X')) :
    (finrank 𝕜 (act B (⨆ k, X.map (c k))) : ℚ) ≤ K * finrank 𝕜 ↥(⨆ k, X.map (c k)) := by
  classical
  have key (s : Finset κ) : FiniteDimensional 𝕜 ↥(s.sup fun k => X.map (c k)) ∧
      (finrank 𝕜 (act B (s.sup fun k => X.map (c k))) : ℚ) ≤
        K * finrank 𝕜 ↥(s.sup fun k => X.map (c k)) := by
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨?_, ?_⟩
      · rw [Finset.sup_empty]
        infer_instance
      · rw [Finset.sup_empty]
        have e : act B (⊥ : Submodule 𝕜 W) = ⊥ := by simp [act]
        rw [e]
        simp
    | insert a s _ ih =>
      obtain ⟨_, ih⟩ := ih
      rw [Finset.sup_insert, sup_comm]
      exact ⟨inferInstance, step B (comm a) hXY hK0 hK min ih⟩
  have e : (⨆ k, X.map (c k)) = Finset.univ.sup fun k => X.map (c k) :=
    (Finset.sup_univ_eq_iSup _).symm
  rw [e]
  exact (key Finset.univ).2

/-- The iterates `𝔅^j X` are sums `Σ_k c_k X` of images under endomorphisms
commuting with every element of `𝔅`. -/
theorem iterate_eq (B : ι → Module.End 𝕜 W) [Finite ι]
    (commB : ∀ i j, Commute (B i) (B j)) (X : Submodule 𝕜 W) (j : ℕ) :
    ∃ (κ : Type u) (_ : Fintype κ) (c : κ → Module.End 𝕜 W),
      (∀ k i, Commute (B i) (c k)) ∧ (act B)^[j] X = ⨆ k, X.map (c k) := by
  have := Fintype.ofFinite ι
  induction j with
  | zero =>
    refine ⟨PUnit, inferInstance, fun _ => 1, fun _ _ => Commute.one_right _, ?_⟩
    simp only [Function.iterate_zero, id_eq, Module.End.one_eq_id, Submodule.map_id,
      ciSup_const]
  | succ j ih =>
    obtain ⟨κ, _, c, comm, e⟩ := ih
    refine ⟨ι × κ, inferInstance, fun p => B p.1 * c p.2,
      fun p i => (commB i p.1).mul_right (comm p.2 i), ?_⟩
    rw [Function.iterate_succ_apply', e, act, iSup_prod]
    refine iSup_congr fun i => ?_
    rw [Submodule.map_iSup]
    refine iSup_congr fun k => ?_
    rw [← Submodule.map_comp, ← Module.End.mul_eq_comp]

/-- **Linear Petridis lemma**, first assertion: `dim 𝔅^j X ≤ K^j dim X`. -/
theorem iterate_le [Finite ι] (B : ι → Module.End 𝕜 W) (commB : ∀ i j, Commute (B i) (B j))
    {Y X : Submodule 𝕜 W} [FiniteDimensional 𝕜 X] (hXY : X ≤ Y) {K : ℚ} (hK0 : 0 ≤ K)
    (hK : (finrank 𝕜 (act B X) : ℚ) = K * finrank 𝕜 X)
    (min : ∀ X' ≤ Y, K * finrank 𝕜 X' ≤ finrank 𝕜 (act B X')) (j : ℕ) :
    (finrank 𝕜 ((act B)^[j] X) : ℚ) ≤ K ^ j * finrank 𝕜 X := by
  induction j with
  | zero =>
    simp only [Function.iterate_zero, id_eq, pow_zero, one_mul]
    exact le_rfl
  | succ j ih =>
    obtain ⟨κ, _, c, comm, e⟩ := iterate_eq B commB X j
    rw [Function.iterate_succ_apply', e]
    rw [e] at ih
    calc (finrank 𝕜 (act B (⨆ k, X.map (c k))) : ℚ)
        ≤ K * finrank 𝕜 ↥(⨆ k, X.map (c k)) := sum_maps B c comm hXY hK0 hK min
      _ ≤ K * (K ^ j * finrank 𝕜 X) := mul_le_mul_of_nonneg_left ih hK0
      _ = K ^ (j + 1) * finrank 𝕜 X := by ring

/-- **Linear Petridis lemma**, second assertion: if `dim 𝔅^k X' ≥ D dim X'`
for every nonzero `X' ≤ Y`, then `dim 𝔅Y ≥ D^{1/k} dim Y`, written as
`D * (dim Y)^k ≤ (dim 𝔅Y)^k`. The minimizer is constructed. -/
theorem lower_bound [Finite ι] (B : ι → Module.End 𝕜 W) (commB : ∀ i j, Commute (B i) (B j))
    {Y : Submodule 𝕜 W} [FiniteDimensional 𝕜 Y] (hY : Y ≠ ⊥) {D : ℚ} (k : ℕ)
    (hD : ∀ X' ≤ Y, X' ≠ ⊥ → D * finrank 𝕜 X' ≤ finrank 𝕜 ((act B)^[k] X')) :
    D * (finrank 𝕜 Y : ℚ) ^ k ≤ (finrank 𝕜 (act B Y) : ℚ) ^ k := by
  classical
  let r : Submodule 𝕜 W → ℚ := fun X' => (finrank 𝕜 (act B X') : ℚ) / finrank 𝕜 X'
  let V : Set ℚ := {q | ∃ X' ≤ Y, X' ≠ ⊥ ∧ q = r X'}
  have fin : V.Finite := by
    let N := finrank 𝕜 (act B Y)
    let n := finrank 𝕜 Y
    refine ((Finset.range (N + 1) ×ˢ Finset.range (n + 1)).finite_toSet.image
      fun p : ℕ × ℕ => (p.1 : ℚ) / p.2).subset ?_
    rintro q ⟨X', hX', _, rfl⟩
    have : FiniteDimensional 𝕜 X' := Submodule.finiteDimensional_of_le hX'
    refine ⟨(finrank 𝕜 (act B X'), finrank 𝕜 X'), ?_, rfl⟩
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_range]
    exact ⟨Nat.lt_succ_of_le (Submodule.finrank_mono (act_mono B hX')),
      Nat.lt_succ_of_le (Submodule.finrank_mono hX')⟩
  obtain ⟨q, ⟨X, hXY, hX0, rfl⟩, hq⟩ := Set.exists_min_image V id fin ⟨r Y, Y, le_rfl, hY, rfl⟩
  have : FiniteDimensional 𝕜 X := Submodule.finiteDimensional_of_le hXY
  have pos (X' : Submodule 𝕜 W) [FiniteDimensional 𝕜 X'] (h : X' ≠ ⊥) :
      (0 : ℚ) < finrank 𝕜 X' := by
    exact_mod_cast Submodule.one_le_finrank_iff.mpr h
  have hK0 : 0 ≤ r X := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hK : (finrank 𝕜 (act B X) : ℚ) = r X * finrank 𝕜 X := by
    simp only [r]
    rw [div_mul_cancel₀ _ (pos X hX0).ne']
  have min : ∀ X' ≤ Y, r X * finrank 𝕜 X' ≤ finrank 𝕜 (act B X') := by
    intro X' hX'
    by_cases z : X' = ⊥
    · rw [z, finrank_bot, Nat.cast_zero, mul_zero]
      exact Nat.cast_nonneg _
    have : FiniteDimensional 𝕜 X' := Submodule.finiteDimensional_of_le hX'
    have h := hq (r X') ⟨X', hX', z, rfl⟩
    simp only [id] at h
    have := (le_div_iff₀ (pos X' z)).mp h
    exact this
  have upper := iterate_le B commB hXY hK0 hK min k
  have lower := hD X hXY hX0
  have hDK : D ≤ r X ^ k := le_of_mul_le_mul_right (lower.trans upper) (pos X hX0)
  have hKY : r X ≤ r Y := hq (r Y) ⟨Y, le_rfl, hY, rfl⟩
  have hpow : r X ^ k ≤ r Y ^ k := pow_le_pow_left₀ hK0 hKY k
  have hY' := pos Y hY
  have : D ≤ (finrank 𝕜 (act B Y) : ℚ) ^ k / (finrank 𝕜 Y : ℚ) ^ k := by
    rw [← div_pow]
    exact hDK.trans hpow
  rwa [le_div_iff₀ (pow_pos hY' k)] at this

end CandidateI.Petridis
