import Core.Printed174
import Mathlib.FieldTheory.Finite.Basic

/-!
# Constancy facts for the constant system (Article II, Lemma `mixed:diffgen`)

`Ω = O 𝕜` is the algebraic closure of `C(x)` with the automorphism `σ` of a
`II155.Setup 𝕜 q`. Two facts of the printed proof of Lemma 5.10 are proved here.

* `finite_stable_constant`: a finite subset of `Ω` stable under
  `t ↦ B(σ t)`, `B` a nonconstant polynomial over `C`, lies in `C` ("All roots
  lie in `C`"). The paper compares `x`-orders. Here a periodic point `s` of the map
  satisfies `s = f(σ^n s)`; Lemma `loc:curve` (`II174.lemma22`) writes `s` as a
  rational function of a root of `x`, and degrees are compared.
* `affine_constant`: a solution of `σ t = κ t + c`, `κ ∈ C^×`, `c ∈ C`, lies in `C`.
-/

set_option autoImplicit false

noncomputable section
namespace CandidateII.Mixed

open II155 II174 Polynomial

section Rational
variable {𝕜 F : Type} [Field 𝕜] [Field F]

theorem rat_const (f : 𝕜[X]) (hf : 1 ≤ f.natDegree) {q : ℕ} (hq : 2 ≤ q) {ξ : 𝕜} (hξ : ξ ≠ 0)
    (p d : 𝕜[X]) (hd : d ≠ 0) (cop : IsCoprime p d) (τ : 𝕜[X] →+* F)
    (inj : Function.Injective τ)
    (h : τ p / τ d = f.eval₂ (τ.comp C)
      (τ (p.comp (C ξ * X ^ q)) / τ (d.comp (C ξ * X ^ q)))) :
    ∃ c : 𝕜, τ p / τ d = τ (C c) := by
  classical
  set S : 𝕜[X] := C ξ * X ^ q with hS
  have degS : S.natDegree = q := natDegree_C_mul_X_pow q ξ hξ
  set N := f.natDegree with hN
  have hf0 : f ≠ 0 := by
    rintro rfl
    simp at hN
    omega
  have hlead : f.coeff N ≠ 0 := by
    rw [hN]
    exact leadingCoeff_ne_zero.mpr hf0
  have hd' : d.comp S ≠ 0 := by
    intro e
    rcases comp_eq_zero_iff.mp e with e | ⟨_, e⟩
    · exact hd e
    · have := congrArg natDegree e
      rw [degS, natDegree_C] at this
      omega
  have tz : ∀ {g : 𝕜[X]}, g ≠ 0 → τ g ≠ 0 := fun hg => (map_ne_zero_iff τ inj).mpr hg
  have cop' : IsCoprime (p.comp S) (d.comp S) := by
    have := cop.map (compRingHom S)
    simpa only [coe_compRingHom_apply] using this
  let W : 𝕜[X] := ∑ i ∈ Finset.range N, C (f.coeff i) * p.comp S ^ i * d.comp S ^ (N - 1 - i)
  let H : 𝕜[X] := C (f.coeff N) * p.comp S ^ N + d.comp S * W
  have hH : τ p / τ d = τ H / τ (d.comp S) ^ N := by
    rw [h, eval₂_eq_sum_range, ← hN, Finset.sum_range_succ, eq_div_iff (pow_ne_zero _ (tz hd'))]
    simp only [H, W, map_add, map_mul, map_sum, map_pow, add_mul, Finset.sum_mul, Finset.mul_sum,
      RingHom.comp_apply, div_pow]
    rw [add_comm]
    congr 1
    · rw [mul_assoc, div_mul_cancel₀ _ (pow_ne_zero _ (tz hd'))]
    · refine Finset.sum_congr rfl fun i hi => ?_
      have hi' : i < N := Finset.mem_range.mp hi
      have e : τ (d.comp S) ^ N = τ (d.comp S) ^ i * (τ (d.comp S) * τ (d.comp S) ^ (N - 1 - i)) := by
        rw [← pow_succ', ← pow_add]
        congr 1
        omega
      rw [e]
      have h1 := pow_ne_zero i (tz hd')
      field_simp
  have cross : p * d.comp S ^ N = H * d := by
    apply inj
    rw [map_mul, map_mul, map_pow]
    exact (div_eq_div_iff (tz hd) (pow_ne_zero _ (tz hd'))).mp hH
  have copH : IsCoprime (d.comp S ^ N) H := by
    apply IsCoprime.pow_left
    apply IsCoprime.add_mul_left_right
    exact IsCoprime.mul_right (isCoprime_one_right.of_isCoprime_of_dvd_right
      ((isUnit_C.mpr (isUnit_iff_ne_zero.mpr hlead)).dvd)) cop'.symm.pow_right
  have dv : d.comp S ^ N ∣ d :=
    copH.dvd_of_dvd_mul_left (cross ▸ dvd_mul_left _ _)
  have le := natDegree_le_of_dvd dv hd
  rw [natDegree_pow, natDegree_comp, degS] at le
  have d0 : d.natDegree = 0 := by
    by_contra hne
    have h1 : 1 ≤ d.natDegree := Nat.one_le_iff_ne_zero.mpr hne
    have h2 : 1 * (d.natDegree * 2) ≤ N * (d.natDegree * q) :=
      Nat.mul_le_mul hf (Nat.mul_le_mul_left _ hq)
    omega
  obtain ⟨δ, rfl⟩ := natDegree_eq_zero.mp d0
  have hδ : δ ≠ 0 := fun e => hd (by rw [e, C_0])
  let p1 : 𝕜[X] := C δ⁻¹ * p
  have inv : τ (C δ⁻¹) = (τ (C δ))⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [← map_mul, ← C_mul, inv_mul_cancel₀ hδ, C_1, map_one]
  have e1 : τ p / τ (C δ) = τ p1 := by rw [map_mul, inv, div_eq_inv_mul]
  have e2 : τ (p.comp S) / τ ((C δ).comp S) = τ (p1.comp S) := by
    rw [C_comp, mul_comp, C_comp, map_mul, inv, div_eq_inv_mul]
  have e3 : p1 = f.comp (p1.comp S) := by
    apply inj
    rw [← e1, h, e2]
    exact (hom_eval₂ f C τ (p1.comp S)).symm
  have dg := congrArg natDegree e3
  rw [natDegree_comp, natDegree_comp, degS, ← hN] at dg
  have p0 : p1.natDegree = 0 := by
    by_contra hne
    have h1 : 1 ≤ p1.natDegree := Nat.one_le_iff_ne_zero.mpr hne
    have h2 : 1 * (p1.natDegree * 2) ≤ N * (p1.natDegree * q) :=
      Nat.mul_le_mul hf (Nat.mul_le_mul_left _ hq)
    omega
  obtain ⟨c, hc⟩ := natDegree_eq_zero.mp p0
  exact ⟨c, by rw [e1, ← hc]⟩

end Rational

variable {𝕜 : Type} [Field 𝕜] {q : ℕ}

theorem sigma_iter_inc (w : Setup 𝕜 q) (n : ℕ) (z : O 𝕜) :
    inc 𝕜 (w.σ^[n] z) = w.a.τ^[n] (inc 𝕜 z) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', w.comm, ih, Function.iterate_succ_apply']

theorem sigma_iter_const (w : Setup 𝕜 q) (n : ℕ) (c : 𝕜) :
    w.σ^[n] (w.world.c c) = w.world.c c :=
  Function.iterate_fixed (w.world.fix c) n

theorem sfix (w : Setup 𝕜 q) (c : 𝕜) : w.σ (w.world.c c) = w.world.c c := w.world.fix c

theorem pow_ext (w : Setup 𝕜 q) (n : ℕ) (x : R 𝕜) :
    ((w.a.τ : RingAut (E 𝕜)) ^ n) (algebraMap (R 𝕜) (E 𝕜) x) =
      algebraMap (R 𝕜) (E 𝕜) ((w.a.f ^ n) x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', pow_succ' w.a.f, mulApp, RingAut.mul_apply, ih]
    exact w.a.ext _

theorem pow_comm (w : Setup 𝕜 q) (n : ℕ) (z : O 𝕜) :
    inc 𝕜 (((w.σ : RingAut (O 𝕜)) ^ n) z) = ((w.a.τ : RingAut (E 𝕜)) ^ n) (inc 𝕜 z) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', pow_succ', RingAut.mul_apply, RingAut.mul_apply, ← ih]
    exact w.comm _

/-- The iterate `σ^n`, as a setup for the exponent `q^n`. -/
def powSetup (w : Setup 𝕜 q) (n : ℕ) (hn : 0 < n) : Setup 𝕜 (q ^ n) where
  a :=
    { pos := w.a.pos.trans (Nat.le_self_pow hn.ne' q)
      f := w.a.f ^ n
      acts := fun y => w.a.iter n y
      τ := (w.a.τ : RingAut (E 𝕜)) ^ n
      ext := pow_ext w n }
  σ := (w.σ : RingAut (O 𝕜)) ^ n
  comm := pow_comm w n

theorem powSetup_sigma (w : Setup 𝕜 q) (n : ℕ) (hn : 0 < n) (z : O 𝕜) :
    (powSetup w n hn).σ z = w.σ^[n] z := by
  change ((w.σ : RingAut (O 𝕜)) ^ n) z = _
  clear hn
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ', RingAut.mul_apply, ih, Function.iterate_succ_apply']

theorem fixed_poly_constant [IsAlgClosed 𝕜] (w : Setup 𝕜 q) (unitq : (q : 𝕜) ≠ 0) (f : 𝕜[X])
    (hf : 1 ≤ f.natDegree) (s : O 𝕜) (hs : s = f.eval₂ w.world.c (w.σ s)) :
    ∃ c : 𝕜, s = w.world.c c := by
  obtain ⟨e, ξ, τ, he, -, tC, tX, mv, ⟨r, hr⟩, -⟩ :=
    (lemma22 w unitq 1 Nat.one_pos).1 s (by
      let := (rho w 1 Nat.one_pos).toAlgebra
      have hmem : ∀ g : 𝕜[X], g.eval₂ w.world.c (w.σ s) ∈
          IntermediateField.adjoin (RatFunc 𝕜) ({w.σ s} : Set (O 𝕜)) := by
        intro g
        rw [eval₂_eq_sum_range]
        refine sum_mem fun i _ => mul_mem ?_ (pow_mem
          (IntermediateField.mem_adjoin_simple_self _ _) _)
        rw [← rho_C w 1 Nat.one_pos]
        exact (IntermediateField.adjoin (RatFunc 𝕜) ({w.σ s} : Set (O 𝕜))).algebraMap_mem _
      have := hmem f
      rwa [← hs] at this)
  have hxne : w.world.x ≠ 0 := by
    intro h
    have := w.world.transcendental X (by rw [eval₂_X, h])
    exact X_ne_zero this
  have une : τ RatFunc.X ≠ 0 := by
    intro h
    rw [h, zero_pow he.ne', pow_one] at tX
    exact hxne tX.symm
  have hξ : ξ ≠ 0 := by
    rintro rfl
    rw [map_zero, zero_mul] at mv
    exact une ((map_eq_zero w.σ).mp mv)
  let τp : 𝕜[X] →+* O 𝕜 := τ.comp (algebraMap 𝕜[X] (RatFunc 𝕜))
  have inj : Function.Injective τp :=
    τ.injective.comp (IsFractionRing.injective 𝕜[X] (RatFunc 𝕜))
  have tpC : τp.comp C = w.world.c := by
    ext c
    change τ (algebraMap 𝕜[X] (RatFunc 𝕜) (C c)) = _
    rw [RatFunc.algebraMap_C, tC]
  have tpX : τp X = τ RatFunc.X := by
    change τ (algebraMap 𝕜[X] (RatFunc 𝕜) X) = _
    rw [RatFunc.algebraMap_X]
  have tpe : ∀ g : 𝕜[X], τp g = g.eval₂ w.world.c (τ RatFunc.X) := by
    intro g
    rw [← tpC, ← tpX, ← hom_eval₂, eval₂_C_X]
  have act : ∀ g : 𝕜[X], w.σ (τp g) = τp (g.comp (C ξ * X ^ q)) := by
    intro g
    rw [comp, hom_eval₂, tpC, map_mul, map_pow, tpX, show τp (C ξ) = w.world.c ξ from
      RingHom.congr_fun tpC ξ, ← mv, tpe]
    change w.σ.toRingHom _ = _
    rw [hom_eval₂]
    congr 1
    exact RingHom.ext w.world.fix
  have hrs : s = τp r.num / τp r.denom := by
    rw [← hr]
    conv_lhs => rw [← RatFunc.num_div_denom r]
    rw [map_div₀]
    rfl
  obtain ⟨c, hc⟩ := rat_const f hf w.a.pos hξ r.num r.denom r.denom_ne_zero
    (RatFunc.isCoprime_num_denom r) τp inj (by
      rw [tpC, ← act, ← act, ← map_div₀ w.σ, ← hrs]
      exact hs)
  exact ⟨c, by rw [hrs, hc]; exact RingHom.congr_fun tpC c⟩

/-- `t ↦ B(σ t)`, iterated. -/
theorem iterate_twist (w : Setup 𝕜 q) (B : 𝕜[X]) (n : ℕ) (t : O 𝕜) :
    (fun z => B.eval₂ w.world.c (w.σ z))^[n] t =
      (B.comp^[n] X).eval₂ w.world.c (w.σ^[n] t) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply' B.comp, eval₂_comp]
    congr 1
    change w.σ.toRingHom _ = _
    rw [hom_eval₂, Function.iterate_succ_apply',
      show w.σ.toRingHom.comp w.world.c = w.world.c from RingHom.ext w.world.fix]
    rfl

theorem poly_root_constant [IsAlgClosed 𝕜] (w : Setup 𝕜 q) (g : 𝕜[X]) (hg : 1 ≤ g.natDegree)
    (t : O 𝕜) (c : 𝕜) (h : g.eval₂ w.world.c t = w.world.c c) : ∃ d : 𝕜, t = w.world.c d := by
  have ne : g - C c ≠ 0 := by
    intro e
    have := congrArg natDegree (sub_eq_zero.mp e)
    rw [natDegree_C] at this
    omega
  obtain ⟨d, hd⟩ := (IsAlgClosed.splits (g - C c)).mem_range_of_isRoot ne (i := w.world.c) (x := t)
    (by rw [IsRoot.def, eval_map, eval₂_sub, h, eval₂_C, sub_self])
  exact ⟨d, hd.symm⟩

/-- A finite subset of `Ω` stable under `t ↦ B(σ t)`, `B ∈ C[Y]` nonconstant, lies in `C`. -/
theorem finite_stable_constant [IsAlgClosed 𝕜] (w : Setup 𝕜 q) (unitq : (q : 𝕜) ≠ 0) (B : 𝕜[X])
    (hB : 1 ≤ B.natDegree) (V : Set (O 𝕜)) (hV : V.Finite)
    (st : ∀ t ∈ V, B.eval₂ w.world.c (w.σ t) ∈ V) (t : O 𝕜) (ht : t ∈ V) :
    ∃ c : 𝕜, t = w.world.c c := by
  let T := fun z : O 𝕜 => B.eval₂ w.world.c (w.σ z)
  have orbit : ∀ n, T^[n] t ∈ V := by
    intro n
    induction n with
    | zero => exact ht
    | succ n ih => rw [Function.iterate_succ_apply']; exact st _ ih
  obtain ⟨k, n, hkn, e⟩ := hV.exists_lt_map_eq_of_forall_mem (f := fun n : ℕ => T^[n] t) orbit
  have hpos : 0 < n - k := by omega
  have deg : ∀ n, 1 ≤ (B.comp^[n] X).natDegree := by
    intro n
    rw [natDegree_iterate_comp, natDegree_X, mul_one]
    exact Nat.one_le_pow _ _ hB
  have per : T^[k] t = T^[n - k] (T^[k] t) := by
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel hkn.le]
    exact e
  obtain ⟨c, hc⟩ := fixed_poly_constant (powSetup w (n - k) hpos)
    (by rw [Nat.cast_pow]; exact pow_ne_zero _ unitq) (B.comp^[n - k] X) (deg _) (T^[k] t) (by
      rw [powSetup_sigma]
      exact per.trans (iterate_twist w B (n - k) (T^[k] t)))
  have hc' : (B.comp^[k] X).eval₂ w.world.c (w.σ^[k] t) = w.world.c c :=
    (iterate_twist w B k t).symm.trans hc
  obtain ⟨d, hd⟩ := poly_root_constant w _ (deg k) _ _ hc'
  refine ⟨d, (w.σ.injective.iterate k) ?_⟩
  rw [hd, sigma_iter_const]

variable {l : ℕ} [hp : Fact l.Prime]

theorem unit_torsion [Algebra (ZMod l) 𝕜] [Algebra.IsAlgebraic (ZMod l) 𝕜] (c : 𝕜) (hc : c ≠ 0) :
    ∃ n : ℕ, 0 < n ∧ c ^ n = 1 := by
  let S := Algebra.adjoin (ZMod l) ({c} : Set 𝕜)
  have : Module.Finite (ZMod l) S := Algebra.finite_adjoin_simple_of_isIntegral
    (show IsIntegral (ZMod l) c from (Algebra.IsAlgebraic.isAlgebraic c).isIntegral)
  have : Finite S := Module.finite_of_finite (ZMod l)
  let a : S := ⟨c, Algebra.subset_adjoin (Set.mem_singleton c)⟩
  obtain ⟨m, n, hmn, e⟩ := Set.finite_univ.exists_lt_map_eq_of_forall_mem (f := fun n : ℕ => a ^ n)
    (fun _ => Set.mem_univ _)
  have E := congrArg (fun y : S => y.val) e
  simp only [SubmonoidClass.coe_pow] at E
  refine ⟨n - m, by omega, ?_⟩
  apply mul_left_cancel₀ (pow_ne_zero m hc)
  rw [← pow_add, Nat.add_sub_of_le hmn.le, mul_one]
  exact E.symm

/-- A solution of `σ t = κ t + c` with `κ ∈ C^×` and `c ∈ C` is constant. -/
theorem affine_constant [IsAlgClosed 𝕜] [CharP 𝕜 l] [Algebra (ZMod l) 𝕜]
    [Algebra.IsAlgebraic (ZMod l) 𝕜] (w : Setup 𝕜 q) (t : O 𝕜) (κ c : 𝕜) (hκ : κ ≠ 0)
    (h : w.σ t = w.world.c κ * t + w.world.c c) : ∃ d : 𝕜, t = w.world.c d := by
  have it : ∀ n, ∃ d : 𝕜, w.σ^[n] t = w.world.c (κ ^ n) * t + w.world.c d := by
    intro n
    induction n with
    | zero => exact ⟨0, by simp⟩
    | succ n ih =>
      obtain ⟨d, hd⟩ := ih
      refine ⟨κ ^ n * c + d, ?_⟩
      rw [Function.iterate_succ_apply', hd, map_add, map_mul, sfix, sfix, h]
      simp only [pow_succ, map_add, map_mul]
      ring
  obtain ⟨N, hN, kN⟩ := unit_torsion (l := l) κ hκ
  obtain ⟨d, hd⟩ := it N
  rw [kN, map_one, one_mul] at hd
  have rep : ∀ m : ℕ, w.σ^[N * m] t = t + w.world.c (m * d) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.mul_succ, Nat.add_comm, Function.iterate_add_apply, ih]
      have : ∀ z y, w.σ^[N] (z + w.world.c y) = w.σ^[N] z + w.world.c y := by
        intro z y
        rw [iterate_map_add, sigma_iter_const]
      rw [this, hd, add_assoc, ← map_add]
      congr 2
      push_cast
      ring
  have fin := rep l
  rw [CharP.cast_eq_zero, zero_mul, map_zero, add_zero] at fin
  obtain ⟨a, ha⟩ := w.fixed (N * l) (Nat.mul_pos hN hp.out.pos) t (by
    rw [← fin]
    conv_rhs => rw [fin]
    have : ∀ (n : ℕ) (z : O 𝕜), (w.σ.toRingHom ^ n) z = w.σ^[n] z := by
      intro n
      induction n with
      | zero => intro z; simp
      | succ n ih =>
        intro z
        rw [pow_succ', mulApp, ih, Function.iterate_succ_apply']
        rfl
    rw [this, fin, fin])
  exact ⟨a, ha⟩

end CandidateII.Mixed
