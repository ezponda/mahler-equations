import CandidateII.Mixed.ConstLevels
import CandidateII.Mixed.ConstActual
import CandidateII.Mixed.JointLevels
import Mathlib.RingTheory.WittVector.Truncated

/-!
# The constant system on finitely many sites with lengths (Article II, Lemma 5.9, `mixed:reduction`)

The printed system has finitely many constant sites `m`, each with a length `N_m`, and its variables are the
coordinates of `∏_m W_{N_m}^r`. The children satisfy `N_{dm} ≥ N_m - 1` when `N_m > 1`.

* `siteRho`, `siteLen`: `ρ(m)` and `N_m = N - ρ(m)` as in `norm:sites`; `siteLen_child`, `sites_finite`.
* `Closes`, `Solves`: the condition on the lengths and the equation `X = Φ_c(σ X)` below them.
* `cut_motion_mem`: the equation of a translated solution uses only coordinates below the lengths.
* `const_cut_reduction`: Lemma 5.9 for the constant system alone, truncated; `const_cut_actual`: the same at the
  reduced Witt coordinates of the given series.

No external input.
-/

set_option autoImplicit false

noncomputable section
namespace CandidateII.Joint.Cut

open WittVector II155 CandidateII.Mixed
open scoped Classical

section Rho

/-- `ρ(m)`: the least number of letters of `I` (with multiplicity) that lead from a site of `M0` to `m`;
`⊤` when there is none. -/
def siteRho (M0 I : Finset ℕ) (m : ℕ) : ℕ∞ :=
  ⨅ p : {p : ℕ × (ℕ → ℕ) // p.1 ∈ M0 ∧ m = p.1 * ∏ d ∈ I, d ^ p.2 d}, ((∑ d ∈ I, p.val.2 d : ℕ) : ℕ∞)

/-- The length `N_m = N - ρ(m)`; it is `0` outside the list `ρ(m) < N`. -/
def siteLen (M0 I : Finset ℕ) (N m : ℕ) : ℕ := ((N : ℕ∞) - siteRho M0 I m).toNat

/-- Appending a letter costs one step. -/
theorem siteRho_mul (M0 : Finset ℕ) {I : Finset ℕ} {d : ℕ} (hd : d ∈ I) (m : ℕ) :
    siteRho M0 I (d * m) ≤ siteRho M0 I m + 1 := by
  rcases isEmpty_or_nonempty {p : ℕ × (ℕ → ℕ) // p.1 ∈ M0 ∧ m = p.1 * ∏ d ∈ I, d ^ p.2 d} with h | h
  · have h1 : siteRho M0 I m = ⊤ := iInf_of_empty _
    rw [h1, top_add]
    exact le_top
  · obtain ⟨⟨⟨m0, u⟩, h0, hm⟩, e⟩ := ENat.exists_eq_iInf
      fun p : {p : ℕ × (ℕ → ℕ) // p.1 ∈ M0 ∧ m = p.1 * ∏ d ∈ I, d ^ p.2 d} => ((∑ d ∈ I, p.val.2 d : ℕ) : ℕ∞)
    have h1 : siteRho M0 I m = ((∑ x ∈ I, u x : ℕ) : ℕ∞) := e.symm
    have hp : ∏ x ∈ I, x ^ (if x = d then 1 else 0) = d := by
      simp only [pow_ite, pow_one, pow_zero, Finset.prod_ite_eq', hd, ite_true]
    have hs : ∑ x ∈ I, (if x = d then 1 else 0) = 1 := by
      simp only [Finset.sum_ite_eq', hd, ite_true]
    refine (iInf_le _ ⟨(m0, fun x => u x + if x = d then 1 else 0), h0, ?_⟩).trans ?_
    · rw [h1]
      simp only [Finset.sum_add_distrib, hs]
      push_cast
      exact le_rfl
    · simp only [pow_add, Finset.prod_mul_distrib, hp]
      have hm' : m = m0 * ∏ x ∈ I, x ^ u x := hm
      rw [hm']
      ring

theorem siteLen_pos {M0 I : Finset ℕ} {N m : ℕ} : 0 < siteLen M0 I N m ↔ siteRho M0 I m < N := by
  unfold siteLen
  cases siteRho M0 I m using ENat.recTopCoe with
  | top => simp
  | coe a =>
    rw [← ENat.natCast_sub, ENat.toNat_natCast, ENat.natCast_lt_natCast]
    omega

/-- `N_{dm} ≥ N_m - 1`. -/
theorem siteLen_child (M0 : Finset ℕ) {I : Finset ℕ} {d : ℕ} (hd : d ∈ I) (N m : ℕ) :
    siteLen M0 I N m ≤ siteLen M0 I N (d * m) + 1 := by
  have h := siteRho_mul M0 hd m
  unfold siteLen
  revert h
  cases siteRho M0 I m using ENat.recTopCoe with
  | top => simp
  | coe a =>
    cases siteRho M0 I (d * m) using ENat.recTopCoe with
    | top =>
      intro h
      exact absurd (top_le_iff.mp h) (ENat.natCast_ne_top (a + 1))
    | coe b =>
      intro h
      have h1 : b ≤ a + 1 := by exact_mod_cast h
      rw [← ENat.natCast_sub, ← ENat.natCast_sub, ENat.toNat_natCast, ENat.toNat_natCast]
      omega

/-- The list of sites `ρ(m) < N` is finite. -/
theorem sites_finite (M0 I : Finset ℕ) (N : ℕ) : {m : ℕ | siteRho M0 I m < N}.Finite := by
  refine ((M0 ×ˢ Fintype.piFinset fun _ : I => Finset.range N).image
    fun p : ℕ × (I → ℕ) => p.1 * ∏ d : I, d.val ^ p.2 d).finite_toSet.subset ?_
  intro m hm
  obtain ⟨⟨⟨m0, u⟩, h0, h1⟩, h2⟩ := iInf_lt_iff.mp (show siteRho M0 I m < N from hm)
  have h3 : ∑ d ∈ I, u d < N := by exact_mod_cast h2
  refine Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨(m0, fun d => u d.val), ?_, ?_⟩)
  · refine Finset.mem_product.mpr ⟨h0, Fintype.mem_piFinset.mpr fun d => Finset.mem_range.mpr ?_⟩
    exact (Finset.single_le_sum (fun _ _ => Nat.zero_le _) d.2).trans_lt h3
  · exact (congrArg (m0 * ·) (Finset.prod_coe_sort I fun d => d ^ u d)).trans h1.symm

end Rho

section Agree
variable {l : ℕ} [hp : Fact l.Prime] {R : Type} [CommRing R]

/-- Equality of the first `n` Witt coordinates. -/
def Agree (n : ℕ) (x y : WittVector l R) : Prop := WittVector.truncate n x = WittVector.truncate n y

theorem agree_iff {n : ℕ} {x y : WittVector l R} : Agree n x y ↔ ∀ k < n, x.coeff k = y.coeff k := by
  constructor
  · intro h k hk
    have h1 := congrArg (fun z => TruncatedWittVector.coeff ⟨k, hk⟩ z) h
    simpa only [WittVector.coeff_truncate] using h1
  · intro h
    refine TruncatedWittVector.ext fun i => ?_
    rw [WittVector.coeff_truncate, WittVector.coeff_truncate]
    exact h i.val i.2

theorem Agree.add {n : ℕ} {x y x' y' : WittVector l R} (h : Agree n x y) (h' : Agree n x' y') :
    Agree n (x + x') (y + y') := by
  unfold Agree at *
  rw [map_add, map_add, h, h']

theorem Agree.mul_left {n : ℕ} {x y : WittVector l R} (c : WittVector l R) (h : Agree n x y) :
    Agree n (c * x) (c * y) := by
  unfold Agree at *
  rw [map_mul, map_mul, h]

theorem agree_sum {A : Type} {n : ℕ} (s : Finset A) (f g : A → WittVector l R)
    (h : ∀ i ∈ s, Agree n (f i) (g i)) : Agree n (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  unfold Agree at *
  rw [map_sum, map_sum]
  exact Finset.sum_congr rfl h

theorem agree_frob [CharP R l] {n : ℕ} {x y : WittVector l R} (h : Agree n x y) :
    Agree n (frobenius x) (frobenius y) :=
  agree_iff.mpr fun k hk => by
    rw [coeff_frobenius_charP, coeff_frobenius_charP, agree_iff.mp h k hk]

/-- Multiplication by `ℓ` uses one level less. -/
theorem agree_mul_p [CharP R l] {n : ℕ} {x y : WittVector l R} (h : Agree n x y) :
    Agree (n + 1) (x * (l : WittVector l R)) (y * (l : WittVector l R)) :=
  agree_iff.mpr fun k hk => by
    cases k with
    | zero => rw [mul_charP_coeff_zero, mul_charP_coeff_zero]
    | succ k => rw [mul_charP_coeff_succ, mul_charP_coeff_succ, agree_iff.mp h k (by omega)]

/-- The Witt vector with the coordinates of `x` below `N` and `0` from `N` on. -/
def cut (N : ℕ) (x : WittVector l R) : WittVector l R :=
  WittVector.mk l fun k => if k < N then x.coeff k else 0

omit hp in
theorem cut_coeff {N k : ℕ} (h : k < N) (x : WittVector l R) : (cut N x).coeff k = x.coeff k := by
  rw [cut, coeff_mk, ite_eq_left h]

omit hp in
theorem cut_coeff_zero {N k : ℕ} (h : ¬ k < N) (x : WittVector l R) : (cut N x).coeff k = 0 := by
  rw [cut, coeff_mk, ite_eq_right h]

theorem agree_cut {n N : ℕ} (h : n ≤ N) (x : WittVector l R) : Agree n x (cut N x) :=
  agree_iff.mpr fun _ hk => (cut_coeff (hk.trans_le h) x).symm

/-- The level `n` of a row of `Φ_c` uses its own variable and its predecessor up to level `n` and the children
below level `n`. -/
theorem lop_agree {𝕜 M : Type} [Field 𝕜] {r : ℕ} (S : ConstWeights l 𝕜 M r) [CharP R l] (κ : 𝕜 →+* R)
    {Y Y' : M × Fin r → WittVector l R} {n : ℕ} {i : M × Fin r} (own : Agree (n + 1) (Y i) (Y' i))
    (ch : ∀ d ∈ S.D, Agree n (Y (S.child d i.1, i.2)) (Y' (S.child d i.1, i.2)))
    (pre : ∀ j, cpar i = some j → Agree (n + 1) (Y j) (Y' j)) :
    Agree (n + 1) (Lop S κ Y i) (Lop S κ Y' i) := by
  have e : Agree (n + 1) ((cpar i).elim 0 Y) ((cpar i).elim 0 Y') := by
    cases h : cpar i with
    | none => rfl
    | some j => exact pre j h
  exact (((own.mul_left _).add ((agree_frob own).mul_left _)).add
    (agree_mul_p (agree_sum _ _ _ fun d hd => (ch d hd).mul_left _))).add e

end Agree

variable {𝕜 : Type} [Field 𝕜] [IsAlgClosed 𝕜] {l q : ℕ} [hp : Fact l.Prime] [CharP 𝕜 l]
  [CharP (O 𝕜) l] {M : Type} {r : ℕ} (w : Setup 𝕜 q) (S : ConstWeights l 𝕜 M r)

/-- The condition on the lengths: `N_{dm} ≥ N_m - 1` when `N_m > 1`. -/
def Closes (N : M → ℕ) : Prop := ∀ m, ∀ d ∈ S.D, 1 < N m → N m ≤ N (S.child d m) + 1

/-- The right-hand side `Φ_c(σ X)` of the constant system. -/
def rhs (u : M → WittVector l (O 𝕜)) (X : M × Fin r → WittVector l (E 𝕜)) (i : M × Fin r) :
    WittVector l (E 𝕜) :=
  WittVector.map (inc 𝕜) (cvec u i) + WittVector.map w.a.τ.toRingHom (Lop S ((inc 𝕜).comp w.world.c) X i)

/-- `X` solves the constant system in `∏_m W_{N_m}^r`. -/
def Solves (N : M → ℕ) (u : M → WittVector l (O 𝕜)) (X : M × Fin r → WittVector l (E 𝕜)) : Prop :=
  ∀ i, ∀ k < N i.1, (X i).coeff k = (rhs w S u X i).coeff k

/-- The coordinates below the lengths. -/
abbrev TKey (N : M → ℕ) (r : ℕ) := {k : CKey M r // k.2 < N k.1.1}

/-- The translated coordinates below the lengths. -/
def Tc (X : M × Fin r → WittVector l (E 𝕜)) (N : M → ℕ) (g : CG l 𝕜 M r) (k : TKey N r) : E 𝕜 := Zc X g k.val

omit [IsAlgClosed 𝕜] [CharP 𝕜 l] [CharP (O 𝕜) l] in
theorem translated_any (X : M × Fin r → WittVector l (E 𝕜)) (u : M → WittVector l (O 𝕜))
    (g : CG l 𝕜 M r) (i : M × Fin r) :
    WittVector.map w.a.τ.symm.toRingHom (rhs w S u X i + WittVector.map (inc 𝕜) (Fc w S g i)) =
      WittVector.map (inc 𝕜) (WittVector.map w.σ.symm.toRingHom (cvec u i)) +
        Lop S ((inc 𝕜).comp w.world.c) (fun k => X k + WittVector.map (inc 𝕜) (g k)) i := by
  have t1 : ∀ z, w.a.τ.symm (inc 𝕜 z) = inc 𝕜 (w.σ.symm z) := by
    intro z
    rw [RingEquiv.symm_apply_eq, ← w.comm, w.σ.apply_symm_apply]
  have e1 : ∀ v : WittVector l (O 𝕜), WittVector.map w.a.τ.symm.toRingHom (WittVector.map (inc 𝕜) v) =
      WittVector.map (inc 𝕜) (WittVector.map w.σ.symm.toRingHom v) := by
    intro v
    ext n
    simp only [map_coeff]
    exact t1 _
  have e2 : ∀ v : WittVector l (E 𝕜),
      WittVector.map w.a.τ.symm.toRingHom (WittVector.map w.a.τ.toRingHom v) = v := by
    intro v
    ext n
    simp only [map_coeff]
    exact w.a.τ.symm_apply_apply _
  have e3 : ∀ v : WittVector l (O 𝕜),
      WittVector.map w.σ.symm.toRingHom (WittVector.map w.σ.toRingHom v) = v := by
    intro v
    ext n
    simp only [map_coeff]
    exact w.σ.symm_apply_apply _
  have e4 : (w.σ.symm.toRingHom).comp w.world.c = w.world.c := by
    ext c
    change w.σ.symm (w.world.c c) = _
    rw [RingEquiv.symm_apply_eq, sfix]
  rw [Lop_add, rhs, map_add, map_add, e1, e2, e1, Fc_apply, Lop_map, Lop_map, e4]
  simp only [e3]
  rw [add_assoc]

section Motion
variable {w S} {N : M → ℕ} {u : M → WittVector l (O 𝕜)} {X : M × Fin r → WittVector l (E 𝕜)}

omit [IsAlgClosed 𝕜] [CharP 𝕜 l] in
/-- The motion of a coordinate below the lengths, modulo any ring of functions that contains the constants, the
lower levels below the lengths and the predecessor. -/
theorem cut_motion_mem (len : Closes S N) (sol : Solves w S N u X)
    (A : Subring (CG l 𝕜 M r → E 𝕜)) (hA : ∀ a : O 𝕜, (fun _ => inc 𝕜 a) ∈ A)
    (k : CKey M r) (hk : k.2 < N k.1.1)
    (low : ∀ i, ∀ n < k.2, n < N i.1 → (fun x => Zc X x (i, n)) ∈ A)
    (pre : ∀ j, cpar k.1 = some j → (fun x => Zc X x (j, k.2)) ∈ A) :
    (fun x => w.a.τ.symm (Zc X (Fc w S x) k) -
      inc 𝕜 (w.world.c ((S.a k.1.2).coeff 0 ^ l ^ k.2)) * Zc X x k -
      inc 𝕜 (w.world.c ((S.b k.1.2).coeff 0 ^ l ^ k.2)) * Zc X x k ^ l) ∈ A := by
  have : CharP (E 𝕜) l := charP_of_injective_ringHom (inc 𝕜).injective l
  let κ : 𝕜 →+* E 𝕜 := (inc 𝕜).comp w.world.c
  let y : CG l 𝕜 M r → M × Fin r → WittVector l (E 𝕜) := fun x i => X i + WittVector.map (inc 𝕜) (x i)
  let y' : CG l 𝕜 M r → M × Fin r → WittVector l (E 𝕜) := fun x i => cut (N i.1) (y x i)
  let U : WittVector l (E 𝕜) := WittVector.map (inc 𝕜) (WittVector.map w.σ.symm.toRingHom (cvec u k.1))
  have cc : ∀ x i n, n < N i.1 → (y' x i).coeff n = Zc X x (i, n) := fun x i n hn => cut_coeff hn _
  have H := Lop_fun S (A := A) κ (fun c => hA _) y' U
    (fun n => by
      simp only [U, map_coeff]
      exact hA _) k.2 k.1
    (fun i n hn => by
      by_cases h : n < N i.1
      · simp only [cc _ i n h]
        exact low i n hn h
      · have e : (fun x => (y' x i).coeff n) = fun _ => (0 : E 𝕜) :=
          funext fun x => cut_coeff_zero h _
        rw [e]
        exact A.zero_mem)
    (fun j hj => by
      have h : k.2 < N j.1 := by rwa [(cpar_some hj).1]
      simp only [cc _ j k.2 h]
      exact pre j hj)
  have key : ∀ x, w.a.τ.symm (Zc X (Fc w S x) k) = (U + Lop S κ (y' x) k.1).coeff k.2 := by
    intro x
    have h1 : Agree (k.2 + 1) (X k.1) (rhs w S u X k.1) :=
      agree_iff.mpr fun n hn => sol k.1 n (by omega)
    have h2 := h1.add (show Agree (k.2 + 1) (WittVector.map (inc 𝕜) (Fc w S x k.1)) _ from rfl)
    have h3 := congrArg (fun z => z.coeff k.2) (translated_any w S X u x k.1)
    simp only [map_coeff] at h3
    have h4 : Agree (k.2 + 1) (Lop S κ (y x) k.1) (Lop S κ (y' x) k.1) := by
      refine lop_agree S κ (agree_cut (by omega) _) (fun d hd => agree_cut ?_ _) fun j hj => agree_cut ?_ _
      · by_cases h0 : k.2 = 0
        · rw [h0]
          exact Nat.zero_le _
        · have h5 := len k.1.1 d hd (by omega)
          change k.2 ≤ N (S.child d k.1.1)
          omega
      · rw [(cpar_some hj).1]
        omega
    calc w.a.τ.symm (Zc X (Fc w S x) k)
        = w.a.τ.symm ((rhs w S u X k.1 + WittVector.map (inc 𝕜) (Fc w S x k.1)).coeff k.2) :=
          congrArg _ (agree_iff.mp h2 k.2 (Nat.lt_succ_self _))
      _ = (U + Lop S κ (y x) k.1).coeff k.2 := h3
      _ = _ := agree_iff.mp ((show Agree (k.2 + 1) U U from rfl).add h4) k.2 (Nat.lt_succ_self _)
  have e : (fun x => w.a.τ.symm (Zc X (Fc w S x) k) -
      inc 𝕜 (w.world.c ((S.a k.1.2).coeff 0 ^ l ^ k.2)) * Zc X x k -
      inc 𝕜 (w.world.c ((S.b k.1.2).coeff 0 ^ l ^ k.2)) * Zc X x k ^ l) =
      fun x => (U + Lop S κ (y' x) k.1).coeff k.2 - κ ((S.a k.1.2).coeff 0 ^ l ^ k.2) * (y' x k.1).coeff k.2 -
        κ ((S.b k.1.2).coeff 0 ^ l ^ k.2) * (y' x k.1).coeff k.2 ^ l := by
    funext x
    rw [key x, cc x k.1 k.2 hk]
    rfl
  rw [e]
  exact H

omit [IsAlgClosed 𝕜] [CharP 𝕜 l] [CharP (O 𝕜) l] in
theorem cut_shift0 (i : TKey N r) (h0 : grk i.val = 0) (h : CG l 𝕜 M r) :
    (fun x => Tc X N (x + h) i) ∈ polyIn (inc 𝕜) (Tc X N) {i | grk i.val = 0} := by
  have hi := grk_eq_zero.mp h0
  have e : (fun x => Tc X N (x + h) i) = (fun x => Tc X N x i) + fun _ => inc 𝕜 ((h i.val.1).coeff 0) := by
    funext x
    simp only [Tc, Zc, Pi.add_apply, hi, map_add, ← add_assoc]
    rw [add_coeff_zero, map_coeff]
  rw [e]
  exact add_mem (coord_mem_polyIn h0) (const_mem_polyIn _)

omit [IsAlgClosed 𝕜] [CharP 𝕜 l] in
theorem cut_shift (k : TKey N r) (hk : 0 < grk k.val) (h : CG l 𝕜 M r) :
    (fun x => Tc X N (x + h) k - Tc X N x k) ∈
      polyIn (inc 𝕜) (Tc X N) {i | grk i.val < grk k.val} := by
  have hk2 : k.val.2 ≠ 0 := fun e => hk.ne' (grk_eq_zero.mpr e)
  have : CharP (E 𝕜) l := charP_of_injective_ringHom (inc 𝕜).injective l
  have H := shift_fun (A := polyIn (inc 𝕜) (Tc X N) {i | grk i.val < grk k.val})
    (fun x : CG l 𝕜 M r => X k.val.1 + WittVector.map (inc 𝕜) (x k.val.1))
    (WittVector.map (inc 𝕜) (h k.val.1)) k.val.2
    (fun i hi => coord_mem_polyIn (Z := Tc X N) (k := ⟨(k.val.1, i), hi.trans k.2⟩)
      (grk_lt hk2 (crk_level hi)))
    (fun i => by
      simp only [map_coeff]
      exact const_mem_polyIn _)
  convert H using 1
  funext x
  simp only [Tc, Zc, Pi.add_apply, map_add, add_assoc]

omit [IsAlgClosed 𝕜] [CharP 𝕜 l] in
theorem cut_motion0 (len : Closes S N) (sol : Solves w S N u X) (i : TKey N r) (h0 : grk i.val = 0) :
    (fun x => w.a.τ.symm (Tc X N (Fc w S x) i)) ∈ polyIn (inc 𝕜) (Tc X N) {i | grk i.val = 0} := by
  have hi := grk_eq_zero.mp h0
  have co : (fun x => Tc X N x i) ∈ polyIn (inc 𝕜) (Tc X N) {i | grk i.val = 0} := coord_mem_polyIn h0
  have H := cut_motion_mem len sol (polyIn (inc 𝕜) (Tc X N) {i | grk i.val = 0}) const_mem_polyIn i.val i.2
    (fun j n hn => absurd hn (by rw [hi]; exact Nat.not_lt_zero n))
    (fun j hj => coord_mem_polyIn (Z := Tc X N)
      (k := ⟨(j, i.val.2), show i.val.2 < N j.1 by rw [(cpar_some hj).1]; exact i.2⟩) (grk_eq_zero.mpr hi))
  have H2 := add_mem (add_mem H (mul_mem (const_mem_polyIn
    (w.world.c ((S.a i.val.1.2).coeff 0 ^ l ^ i.val.2))) co)) (mul_mem (const_mem_polyIn
    (w.world.c ((S.b i.val.1.2).coeff 0 ^ l ^ i.val.2))) (pow_mem co l))
  convert H2 using 1
  funext x
  simp only [Pi.add_apply, Pi.mul_apply, Pi.pow_apply, Tc]
  ring

omit [IsAlgClosed 𝕜] [CharP 𝕜 l] in
theorem cut_motion (len : Closes S N) (sol : Solves w S N u X) (k : TKey N r) (hk : 0 < grk k.val) :
    ∃ a b : O 𝕜, b ≠ 0 ∧
    (fun x => w.a.τ.symm (Tc X N (Fc w S x) k) - inc 𝕜 a * Tc X N x k - inc 𝕜 b * Tc X N x k ^ l) ∈
      polyIn (inc 𝕜) (Tc X N) {i | grk i.val < grk k.val} := by
  have hk2 : k.val.2 ≠ 0 := fun e => hk.ne' (grk_eq_zero.mpr e)
  exact ⟨_, _, (map_ne_zero w.world.c).mpr (pow_ne_zero _ (S.b0 k.val.1.2)),
    cut_motion_mem len sol _ const_mem_polyIn k.val k.2
      (fun i n hn h => coord_mem_polyIn (Z := Tc X N) (k := ⟨(i, n), h⟩) (grk_lt hk2 (crk_level hn)))
      fun j hj => coord_mem_polyIn (Z := Tc X N)
        (k := ⟨(j, k.val.2), show k.val.2 < N j.1 by rw [(cpar_some hj).1]; exact k.2⟩)
        (grk_lt hk2 (crk_pred hj k.val.2))⟩

end Motion

section Transfer
variable {G Key Key' B Ω F : Type} [AddCommGroup G] [Field Ω] [Field F] {ι : Ω →+* F}

/-- Pure translations for a subfamily of the coordinates. -/
theorem band_comp {σ : Ω ≃+* Ω} {n : ℕ} {T : G →+ G} {π : G →+ (B → Ω)} {Z : G → Key → F} {rk : Key → ℕ}
    (e : Key' → Key) (inj : Function.Injective e) {k : Key'} (h : Band ι σ n T π Z rk (e k)) :
    Band ι σ n T π (fun x k => Z x (e k)) (fun k => rk (e k)) k := by
  obtain ⟨V, p, a, b, ha, hb, null, lift, pur⟩ := h
  exact ⟨V, p, a, b, ha, hb, null, lift, fun x =>
    ⟨fun i hi hik => (pur x).1 (e i) hi fun h => hik (inj h), (pur x).2⟩⟩

/-- Vanishing on a set of translates for a subfamily of the coordinates. -/
theorem total_comp {Z : G → Key → F} (e : Key' → Key) (inj : Function.Injective e) {H : AddSubgroup G}
    (tot : ∀ P : MvPolynomial Key Ω, (∀ x ∈ H, MvPolynomial.eval₂Hom ι (Z x) P = 0) → P = 0)
    (P : MvPolynomial Key' Ω) (h : ∀ x ∈ H, MvPolynomial.eval₂Hom ι (fun k => Z x (e k)) P = 0) : P = 0 := by
  apply MvPolynomial.rename_injective e inj
  rw [map_zero]
  refine tot _ fun x hx => ?_
  rw [MvPolynomial.eval₂Hom_rename]
  exact h x hx

/-- The predecessor of a position does not depend on the site. -/
theorem cpar_site {M M2 R : Type} {r : ℕ} [Zero R] (φ : M → M2) (y : M2 × Fin r → R) (i : M × Fin r) :
    (cpar i).elim 0 (fun k => y (φ k.1, k.2)) = (cpar (φ i.1, i.2)).elim 0 y := by
  unfold cpar
  by_cases h0 : 0 < i.2.val
  · simp only [h0, dite_true, Option.elim_some]
  · simp only [h0, dite_false, Option.elim_none]

end Transfer

section Zero
variable {w S} {N : M → ℕ} {u : M → WittVector l (O 𝕜)} {X : M × Fin r → WittVector l (E 𝕜)}

omit [IsAlgClosed 𝕜] [CharP 𝕜 l] in
/-- The equations of level zero, at the sites of positive length. -/
theorem cut_level_zero (sol : Solves w S N u X) (m : M → ℕ) (hu : ∀ i, (u i).coeff 0 = thetaO w (m i))
    (Y : M × Fin r → PowerSeries 𝕜) (hY : ∀ i, 0 < N i.1 → (X i).coeff 0 = ps 𝕜 (Y i))
    (i : M × Fin r) (hi : 0 < N i.1) :
    inc 𝕜 (cfree w m i) + rows l (inc 𝕜 ∘ fun i => w.world.c ((S.a i.2).coeff 0))
      (inc 𝕜 ∘ fun i => w.world.c ((S.b i.2).coeff 0)) (inc 𝕜 ∘ fun _ => 1) cpar
        (w.a.τ ∘ fun i => ps 𝕜 (Y i)) i = ps 𝕜 (Y i) := by
  have : CharP (E 𝕜) l := charP_of_injective_ringHom (inc 𝕜).injective l
  have h := sol i 0 hi
  have e1 : (cvec u i).coeff 0 = cfree w m i := by
    unfold cvec cfree
    split
    · exact hu _
    · exact zero_coeff _ _ _
  have e2 : ((cpar i).elim 0 X).coeff 0 = (cpar i).elim 0 fun i => ps 𝕜 (Y i) := by
    cases hc : cpar i with
    | none => exact zero_coeff _ _ _
    | some k => exact hY k (by rwa [(cpar_some hc).1])
  have e3 : w.a.τ ((cpar i).elim 0 fun i => ps 𝕜 (Y i)) =
      (cpar i).elim 0 (w.a.τ ∘ fun i => ps 𝕜 (Y i)) := by
    cases cpar i with
    | none => exact map_zero _
    | some k => rfl
  have tc : ∀ c, w.a.τ (inc 𝕜 (w.world.c c)) = inc 𝕜 (w.world.c c) := fun c => by
    rw [← w.comm, sfix]
  rw [rhs, add_coeff_zero, map_coeff, map_coeff, e1, hY i hi, Lop, add_coeff_zero, add_coeff_zero,
    add_coeff_zero, mul_charP_coeff_zero, mul_coeff_zero, mul_coeff_zero, map_coeff, map_coeff,
    coeff_frobenius_charP, hY i hi, e2, add_zero] at h
  rw [h]
  change _ = inc 𝕜 (cfree w m i) + w.a.τ _
  rw [map_add, map_add, map_mul, map_mul, map_pow, e3]
  simp only [RingHom.comp_apply, tc, rows, Function.comp_apply, map_one, one_mul]

omit [IsAlgClosed 𝕜] [CharP 𝕜 l] [CharP (O 𝕜) l] in
/-- The same equations at a family `φ` of sites of positive length. -/
theorem cut_level_zero_on {M2 : Type} (φ : M2 → M) (m : M → ℕ) (Y : M × Fin r → PowerSeries 𝕜)
    (sol0 : ∀ i : M × Fin r, 0 < N i.1 → inc 𝕜 (cfree w m i) +
      rows l (inc 𝕜 ∘ fun i => w.world.c ((S.a i.2).coeff 0))
        (inc 𝕜 ∘ fun i => w.world.c ((S.b i.2).coeff 0)) (inc 𝕜 ∘ fun _ => 1) cpar
          (w.a.τ ∘ fun i => ps 𝕜 (Y i)) i = ps 𝕜 (Y i)) (i : M2 × Fin r) (hi : 0 < N (φ i.1)) :
    inc 𝕜 (cfree w (fun i => m (φ i)) i) +
      rows l (inc 𝕜 ∘ fun i : M2 × Fin r => w.world.c ((S.a i.2).coeff 0))
        (inc 𝕜 ∘ fun i => w.world.c ((S.b i.2).coeff 0)) (inc 𝕜 ∘ fun _ => 1) cpar
          (w.a.τ ∘ fun i => ps 𝕜 (Y (φ i.1, i.2))) i = ps 𝕜 (Y (φ i.1, i.2)) := by
  rw [← sol0 (φ i.1, i.2) hi]
  have e := cpar_site φ (w.a.τ ∘ fun i => ps 𝕜 (Y i)) i
  have e' : (cpar i).elim 0 (w.a.τ ∘ fun i : M2 × Fin r => ps 𝕜 (Y (φ i.1, i.2))) =
      (cpar (φ i.1, i.2)).elim 0 (w.a.τ ∘ fun i => ps 𝕜 (Y i)) := e
  simp only [rows, e']
  rfl

end Zero

omit [IsAlgClosed 𝕜] [CharP 𝕜 l] in
/-- **Article II, Lemma 5.9 (`mixed:reduction`) for the constant system alone, on a finite list of sites with
lengths.** `N m` is the length of the site `m`, zero outside the list. `X` solves the system in
`∏_m W_{N m}^r`. If its coordinates are algebraically dependent over `Ω`, those of level zero carry a relation
`P(X) ∈ Ω` with `P` additive over `Ω`, with a nonzero linear term, and `P(LY) = λ (σP)(Y) + μ (σP)(Y)^ℓ`,
`λ ≠ 0`, and `P` uses only sites of the list. -/
theorem const_cut_reduction [Countable M] {N : M → ℕ} (len : Closes S N) (m : M → ℕ)
    (X : M × Fin r → WittVector l (E 𝕜)) (u : M → WittVector l (O 𝕜))
    (hu : ∀ i, (u i).coeff 0 = thetaO w (m i)) (sol : Solves w S N u X)
    (Y : M × Fin r → PowerSeries 𝕜) (hY : ∀ i, 0 < N i.1 → (X i).coeff 0 = ps 𝕜 (Y i))
    (dep : ¬ Function.Injective
      (MvPolynomial.eval₂Hom (inc 𝕜) (fun k : TKey N r => (X k.val.1).coeff k.val.2))) :
    ∃ K : Finset M, (∀ m ∈ K, 0 < N m) ∧
      II168.Relation l (inc 𝕜) w.σ (fun i : K × Fin r => ps 𝕜 (Y (i.1.val, i.2)))
        (rows l (fun i => w.world.c ((S.a i.2).coeff 0)) (fun i => w.world.c ((S.b i.2).coeff 0))
          (fun _ => 1) cpar) := by
  by_contra no
  push Not at no
  apply dep
  have cn : ∀ {c : 𝕜}, c ≠ 0 → w.world.c c ≠ 0 := fun h => (map_ne_zero w.world.c).mpr h
  have sol0 := cut_level_zero sol m hu Y hY
  have fin : ∀ K : Finset M, (∀ m ∈ K, 0 < N m) → Function.Injective (MvPolynomial.eval₂Hom (inc 𝕜)
      (fun i : K × Fin r => ps 𝕜 (Y (i.1.val, i.2)))) := by
    intro K hK
    rw [injective_iff_map_eq_zero]
    by_contra hne
    push Not at hne
    obtain ⟨P, hP, P0⟩ := hne
    exact no K hK (relation_of_dependence (l := l) (inc 𝕜) w.σ w.a.τ (fun z => (w.comm z).symm)
      (fun i : K × Fin r => w.world.c ((S.a i.2).coeff 0)) (fun i => w.world.c ((S.b i.2).coeff 0))
      (fun _ => 1) cpar (fun i => i.2.val) (fun i j h => by have := (cpar_some h).2; omega)
      (fun i => cn (S.a0 _)) (fun i => cn (S.b0 _)) _ (cfree w fun i : K => m i.val)
      (fun i => cut_level_zero_on (fun i : K => i.val) m Y sol0 i (hK _ i.1.2)) ⟨P, P0, hP⟩)
  have Z0 : Tc X N 0 = fun k : TKey N r => (X k.val.1).coeff k.val.2 := by
    funext k
    rw [Tc, Zc, Pi.zero_apply, map_zero, add_zero]
  rw [← Z0]
  refine graded_generic (inc 𝕜) w.σ w.a.τ (fun z => (w.comm z).symm) (Tc X N) (Fc w S) (fun k => grk k.val)
    cut_shift0 (cut_motion0 len sol) cut_shift (cut_motion len sol) cproj (const_dense w S)
    (fun k hk => band_comp Subtype.val Subtype.val_injective (const_band w S X k.val hk))
    (fun H hH => total_comp Subtype.val Subtype.val_injective (const_total X H hH)) ?_
  rw [injective_iff_map_eq_zero]
  intro P hP
  obtain ⟨s, Q, rfl⟩ := MvPolynomial.exists_finset_rename P
  let K := s.image fun i => i.val.val.1.1
  have lev0 : ∀ i : {k : TKey N r | grk k.val = 0}, i.val.val.2 = 0 := fun i => grk_eq_zero.mp i.2
  have pos : ∀ i : {k : TKey N r | grk k.val = 0}, 0 < N i.val.val.1.1 := fun i =>
    (Nat.zero_le _).trans_lt i.val.2
  let e : s → K × Fin r := fun i =>
    (⟨i.val.val.val.1.1, Finset.mem_image.mpr ⟨i.val, i.2, rfl⟩⟩, i.val.val.val.1.2)
  have ei : Function.Injective e := by
    intro i j hij
    apply Subtype.ext
    apply Subtype.ext
    apply Subtype.ext
    refine Prod.ext (Prod.ext (congrArg (fun z : K × Fin r => z.1.val) hij)
      (congrArg (fun z : K × Fin r => z.2) hij)) ?_
    rw [lev0, lev0]
  have hK : ∀ m ∈ K, 0 < N m := by
    intro m hm
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hm
    exact pos i
  have hQ : Q = 0 := by
    apply MvPolynomial.rename_injective e ei
    apply fin K hK
    rw [map_zero, map_zero, MvPolynomial.eval₂Hom_rename, ← hP, MvPolynomial.eval₂Hom_rename]
    congr 2
    funext i
    simp only [Function.comp_apply, Z0, lev0, hY _ (pos i.val)]
    rfl
  rw [hQ, map_zero]

section Actual
variable {K L : Type} [Field K] [CharZero K] [NormedField L] [NormedAlgebra ℚ_[l] L] (j : K →+* L)
  [Algebra (ZMod l) 𝕜] (hq : 2 ≤ q) (Es : Fin r → ConstEq l q)

/-- The length of the constant site `m`: `N - ρ(m)`, with the letters of all the equations and the starting
sites `M0`. -/
def actualLen (M0 : Finset ℕ) (N : ℕ) (m : CSite l q) : ℕ := siteLen M0 (allLetters Es) N m.val

omit [IsAlgClosed 𝕜] [CharP 𝕜 l] [CharP (O 𝕜) l] [CharZero K] in
theorem actual_closes [CharZero K] (M0 : Finset ℕ) (N : ℕ) : Closes (actualWeights j Es 𝕜) (actualLen Es M0 N) := by
  intro m d hd _
  change siteLen M0 (allLetters Es) N m.val ≤ siteLen M0 (allLetters Es) N (chSite l q d m).val + 1
  unfold chSite
  split
  · exact siteLen_child M0 hd N m.val
  · exact Nat.le_succ _

omit [IsAlgClosed 𝕜] [CharP 𝕜 l] in
/-- **Lemma 5.9 for the constant system alone, at the given series.** The sites are those with `ρ(m) < N`, of
length `N - ρ(m)`, and the coordinates are the reduced Witt coordinates of `W_{[i]}(x^m)` below these lengths.
`P` uses sites of this finite list (`sites_finite`) only. -/
theorem const_cut_actual (M0 : Finset ℕ) (N : ℕ)
    (dep : ¬ Function.Injective (MvPolynomial.eval₂Hom (inc 𝕜)
      (fun k : TKey (actualLen Es M0 N) r => (constTuple j hq Es w k.val.1).coeff k.val.2))) :
    ∃ s : Finset (CSite l q), (∀ m ∈ s, siteRho M0 (allLetters Es) m.val < N) ∧
      II168.Relation l (inc 𝕜) w.σ
        (fun i : s × Fin r => ps 𝕜 (PowerSeries.map (resC j 𝕜)
          (PowerSeries.expand i.1.val.val i.1.val.2.1 (Ser j hq Es i.2))))
        (rows l (fun i => w.world.c (((actualWeights j Es 𝕜).a i.2).coeff 0))
          (fun i => w.world.c (((actualWeights j Es 𝕜).b i.2).coeff 0)) (fun _ => 1) cpar) := by
  obtain ⟨s, hs, rel⟩ := const_cut_reduction w (actualWeights j Es 𝕜) (actual_closes j Es M0 N)
    (fun m : CSite l q => m.val) (constTuple j hq Es w) (thetaW w) (thetaW_zero w)
    (fun i k _ => congrArg (fun z => z.coeff k) (constTuple_eq j hq Es w i))
    (fun k => PowerSeries.map (resC j 𝕜) (PowerSeries.expand k.1.val k.1.2.1 (Ser j hq Es k.2)))
    (fun _ _ => wittRed_zero j w _) dep
  exact ⟨s, fun m hm => siteLen_pos.mp (hs m hm), rel⟩

end Actual

end CandidateII.Joint.Cut
