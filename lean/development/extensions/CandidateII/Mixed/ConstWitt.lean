import CandidateII.Mixed.WittTop
import CandidateII.Mixed.ScalarInduction
import CandidateII.Mixed.ConstZeroGeneric
import Core.Layers164

/-!
# The Witt operator of the constant system (Article II, paragraph before Lemma 5.9)

`Lop S κ Y` is the operator of the printed map `Φ_c` without its input term, on all Witt
levels and at a set `M` of constant sites closed under the letters:
`â_j Y_{m,j} + b̂_j φ Y_{m,j} + ℓ Σ_d ĉ_{j,d} Y_{dm,j} + Y_{m,j-1}`, with constant Witt vectors
`â_j, b̂_j, ĉ_{j,d} ∈ W(C)` whose first coordinates `ā_j, b̄_j` are nonzero.
The printed text truncates to lengths `N_m` with `N_{dm} ≥ N_m - 1`; here all levels are kept and
`M` may be infinite, so no completion of sites is needed.

* `Lop_top`: modulo lower coordinates the level `n` coordinate is
  `ā^{ℓ^n} Y_n + b̄^{ℓ^n} Y_n^ℓ`.
* `Fc`: the additive operator `g ↦ L(σ g)` on the points `G = ∏ W(Ω)`.
* `Fc_solve`: it can be solved triangularly with prescribed low coordinates.
-/

set_option autoImplicit false

noncomputable section
namespace CandidateII.Mixed

open WittVector II155

/-- The reduced weights of the constant system. `child d m` is the site `d m`. -/
structure ConstWeights (l : ℕ) [Fact l.Prime] (𝕜 M : Type) [Field 𝕜] (r : ℕ) where
  a : Fin r → WittVector l 𝕜
  b : Fin r → WittVector l 𝕜
  D : Finset ℕ
  c : Fin r → ℕ → WittVector l 𝕜
  child : ℕ → M → M
  a0 : ∀ j, (a j).coeff 0 ≠ 0
  b0 : ∀ j, (b j).coeff 0 ≠ 0

section Operator
variable {l : ℕ} [hp : Fact l.Prime] {𝕜 : Type} [Field 𝕜] {M : Type} {r : ℕ}
  (S : ConstWeights l 𝕜 M r) {R R' : Type} [CommRing R] [CommRing R']

/-- The linear part of `Φ_c`. -/
def Lop (κ : 𝕜 →+* R) (Y : M × Fin r → WittVector l R) (i : M × Fin r) : WittVector l R :=
  WittVector.map κ (S.a i.2) * Y i + WittVector.map κ (S.b i.2) * frobenius (Y i) +
    (∑ d ∈ S.D, WittVector.map κ (S.c i.2 d) * Y (S.child d i.1, i.2)) * (l : WittVector l R) +
    (cpar i).elim 0 Y

theorem map_map_witt (f : R →+* R') (κ : 𝕜 →+* R) (x : WittVector l 𝕜) :
    WittVector.map f (WittVector.map κ x) = WittVector.map (f.comp κ) x := by
  ext n
  simp only [map_coeff, RingHom.comp_apply]

/-- The Witt vector Frobenius commutes with ring maps. -/
theorem map_frob (f : R →+* R') (z : WittVector l R) :
    WittVector.map f (frobenius z) = frobenius (WittVector.map f z) := by
  ext n
  simp only [coeff_frobenius, map_coeff, MvPolynomial.map_aeval]
  rw [show f.comp (algebraMap ℤ R) = algebraMap ℤ R' from Subsingleton.elim _ _]
  rfl

theorem Lop_map (f : R →+* R') (κ : 𝕜 →+* R) (Y : M × Fin r → WittVector l R) (i : M × Fin r) :
    WittVector.map f (Lop S κ Y i) = Lop S (f.comp κ) (fun k => WittVector.map f (Y k)) i := by
  have e : WittVector.map f ((cpar i).elim 0 Y) = (cpar i).elim 0 fun k => WittVector.map f (Y k) := by
    cases cpar i with
    | none => exact map_zero _
    | some k => rfl
  simp only [Lop, map_add, map_mul, map_sum, map_natCast, map_map_witt, map_frob, e]

theorem Lop_add (κ : 𝕜 →+* R) (Y Y' : M × Fin r → WittVector l R) (i : M × Fin r) :
    Lop S κ (fun k => Y k + Y' k) i = Lop S κ Y i + Lop S κ Y' i := by
  have e : (cpar i).elim 0 (fun k => Y k + Y' k) = (cpar i).elim 0 Y + (cpar i).elim 0 Y' := by
    cases cpar i with
    | none => exact (add_zero _).symm
    | some k => rfl
  simp only [Lop, map_add, mul_add, Finset.sum_add_distrib, e]
  ring

variable [CharP R l]

omit [CharP R l] in
theorem lowIn_const {A : Subring R} {κ : 𝕜 →+* R} (hκ : ∀ c, κ c ∈ A) (x : WittVector l 𝕜) (n : ℕ) :
    (WittVector.map κ x).coeff n ∈ A := by
  rw [map_coeff]
  exact hκ _

theorem lowIn_frob {A : Subring R} {n : ℕ} {y : WittVector l R} (hy : LowIn A n y) :
    LowIn A n (frobenius y) := by
  intro i hi
  rw [coeff_frobenius_charP]
  exact pow_mem (hy i hi) l

theorem Lop_low {A : Subring R} {κ : 𝕜 →+* R} (hκ : ∀ c, κ c ∈ A)
    (Y : M × Fin r → WittVector l R) (n : ℕ) (i : M × Fin r) (low : ∀ k, LowIn A n (Y k)) :
    LowIn A n (Lop S κ Y i) := by
  have c1 : ∀ x : WittVector l 𝕜, LowIn A n (WittVector.map κ x) := fun x i _ => lowIn_const hκ x i
  refine (((c1 _).mul (low i)).add ((c1 _).mul (lowIn_frob (low i)))).add
    ((LowIn.sum _ _ fun d _ => (c1 _).mul (low _)).mul fun i _ => lowIn_natCast l i) |>.add ?_
  cases cpar i with
  | none => exact lowIn_zero
  | some k => exact low k

/-- The coordinate of level `n` of the operator, modulo the lower coordinates. -/
theorem Lop_top {A : Subring R} {κ : 𝕜 →+* R} (hκ : ∀ c, κ c ∈ A)
    (Y : M × Fin r → WittVector l R) (n : ℕ) (i : M × Fin r) (low : ∀ k, LowIn A n (Y k))
    (pre : ∀ j, cpar i = some j → (Y j).coeff n ∈ A) :
    (Lop S κ Y i).coeff n - κ ((S.a i.2).coeff 0 ^ l ^ n) * (Y i).coeff n -
      κ ((S.b i.2).coeff 0 ^ l ^ n) * (Y i).coeff n ^ l ∈ A := by
  have c1 : ∀ x : WittVector l 𝕜, LowIn A n (WittVector.map κ x) := fun x i _ => lowIn_const hκ x i
  have h1 := mul_top (lowIn_const hκ (S.a i.2)) (low i)
  have h2 := mul_top (lowIn_const hκ (S.b i.2)) (lowIn_frob (low i))
  rw [map_coeff, ← map_pow] at h1 h2
  rw [coeff_frobenius_charP] at h2
  have l1 := (c1 (S.a i.2)).mul (low i)
  have l2 := (c1 (S.b i.2)).mul (lowIn_frob (low i))
  have ls : ∀ n, (∀ k, LowIn A n (Y k)) →
      LowIn A n (∑ d ∈ S.D, WittVector.map κ (S.c i.2 d) * Y (S.child d i.1, i.2)) := fun n low =>
    LowIn.sum _ _ fun d _ => LowIn.mul (fun i _ => lowIn_const hκ _ i) (low _)
  have l3 := (ls n low).mul (fun i _ => lowIn_natCast (p := l) (A := A) l i)
  have h3 : ((∑ d ∈ S.D, WittVector.map κ (S.c i.2 d) * Y (S.child d i.1, i.2)) *
      (l : WittVector l R)).coeff n ∈ A := by
    cases n with
    | zero =>
      rw [mul_charP_coeff_zero]
      exact A.zero_mem
    | succ n =>
      rw [mul_charP_coeff_succ]
      exact pow_mem (ls (n + 1) low n (Nat.lt_succ_self n)) l
  have l4 : LowIn A n ((cpar i).elim 0 Y) := by
    cases cpar i with
    | none => exact lowIn_zero
    | some k => exact low k
  have h4 : ((cpar i).elim 0 Y).coeff n ∈ A := by
    cases h : cpar i with
    | none =>
      rw [Option.elim_none, zero_coeff]
      exact A.zero_mem
    | some k => exact pre k h
  have e1 := add_top l1 l2
  have e2 := add_top (l1.add l2) l3
  have e3 := add_top ((l1.add l2).add l3) l4
  have := add_mem (add_mem (add_mem (add_mem (add_mem (add_mem e1 e2) e3) h1) h2) h3) h4
  convert this using 1
  unfold Lop
  ring

end Operator

theorem charP_fun {l : ℕ} {X Y : Type} [Nonempty X] [CommRing Y] [Nontrivial Y] [CharP Y l] :
    CharP (X → Y) l :=
  charP_of_injective_ringHom (f := Pi.constRingHom X Y) (Function.const_injective) l

section Functions
variable {l : ℕ} [hp : Fact l.Prime] {Γ E' : Type} [Nonempty Γ] [Field E'] [CharP E' l]

/-- The level `n` coordinate of a translation by a fixed Witt vector, modulo functions of the lower
coordinates. -/
theorem shift_fun {A : Subring (Γ → E')} (y : Γ → WittVector l E') (c : WittVector l E') (n : ℕ)
    (low : ∀ i < n, (fun g => (y g).coeff i) ∈ A) (hc : ∀ i, (fun _ => c.coeff i) ∈ A) :
    (fun g => (y g + c).coeff n - (y g).coeff n) ∈ A := by
  have : CharP (Γ → E') l := charP_fun
  let Yg : WittVector l (Γ → E') := WittVector.mk l fun n g => (y g).coeff n
  let Cg : WittVector l (Γ → E') := WittVector.mk l fun n _ => c.coeff n
  have h1 : LowIn A n Yg := fun i hi => by
    rw [coeff_mk]
    exact low i hi
  have h2 : ∀ i, Cg.coeff i ∈ A := fun i => by
    rw [coeff_mk]
    exact hc i
  have H := add_mem (add_top h1 fun i _ => h2 i) (h2 n)
  convert H using 1
  funext g
  let ev : (Γ → E') →+* E' := Pi.evalRingHom (fun _ => E') g
  have e1 : WittVector.map ev Yg = y g := by
    ext i
    rw [map_coeff, coeff_mk]
    rfl
  have e2 : WittVector.map ev Cg = c := by
    ext i
    rw [map_coeff, coeff_mk]
    rfl
  have e3 : (Yg + Cg).coeff n g = (y g + c).coeff n := by
    rw [← e1, ← e2, ← map_add, map_coeff]
    rfl
  have e4 : Yg.coeff n g = (y g).coeff n := by
    rw [coeff_mk]
  simp only [Pi.add_apply, Pi.sub_apply, sub_add_cancel, e3, e4]

variable {𝕜 : Type} [Field 𝕜] {M : Type} {r : ℕ} (S : ConstWeights l 𝕜 M r)

/-- The level `n` coordinate of `U + L y`, modulo functions of the lower coordinates: a
linear polynomial in `y_n` and `y_n^ℓ`. -/
theorem Lop_fun {A : Subring (Γ → E')} (κ : 𝕜 →+* E') (hκ : ∀ c, (fun _ => κ c) ∈ A)
    (y : Γ → M × Fin r → WittVector l E') (U : WittVector l E') (hU : ∀ n, (fun _ => U.coeff n) ∈ A)
    (n : ℕ) (i : M × Fin r) (low : ∀ k, ∀ a < n, (fun g => (y g k).coeff a) ∈ A)
    (pre : ∀ j, cpar i = some j → (fun g => (y g j).coeff n) ∈ A) :
    (fun g => (U + Lop S κ (y g) i).coeff n - κ ((S.a i.2).coeff 0 ^ l ^ n) * (y g i).coeff n -
      κ ((S.b i.2).coeff 0 ^ l ^ n) * (y g i).coeff n ^ l) ∈ A := by
  have : CharP (Γ → E') l := charP_fun
  let Yg : M × Fin r → WittVector l (Γ → E') := fun k => WittVector.mk l fun n g => (y g k).coeff n
  let Ug : WittVector l (Γ → E') := WittVector.mk l fun n _ => U.coeff n
  let κg : 𝕜 →+* (Γ → E') := (Pi.constRingHom Γ E').comp κ
  have h1 : ∀ k, LowIn A n (Yg k) := fun k a ha => by
    rw [coeff_mk]
    exact low k a ha
  have h2 : ∀ a, Ug.coeff a ∈ A := fun a => by
    rw [coeff_mk]
    exact hU a
  have T := Lop_top S (κ := κg) hκ Yg n i h1 fun j hj => by
    rw [coeff_mk]
    exact pre j hj
  have H := add_mem (add_mem (add_top (fun a _ => h2 a) (Lop_low S (κ := κg) hκ Yg n i h1)) (h2 n)) T
  convert H using 1
  funext g
  let ev : (Γ → E') →+* E' := Pi.evalRingHom (fun _ => E') g
  have e1 : ∀ k, WittVector.map ev (Yg k) = y g k := by
    intro k
    ext a
    rw [map_coeff, coeff_mk]
    rfl
  have e2 : WittVector.map ev Ug = U := by
    ext a
    rw [map_coeff, coeff_mk]
    rfl
  have ek : ev.comp κg = κ := rfl
  have e3 : (Ug + Lop S κg Yg i).coeff n g = (U + Lop S κ (y g) i).coeff n := by
    have h := Lop_map S ev κg Yg i
    simp only [e1, ek] at h
    rw [← h, ← e2, ← map_add, map_coeff]
    rfl
  have e4 : (Yg i).coeff n g = (y g i).coeff n := by
    rw [coeff_mk]
  have hk : ∀ c, κg c g = κ c := fun _ => rfl
  simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.pow_apply, e3, e4, hk]
  ring

end Functions

section Points
variable {𝕜 : Type} [Field 𝕜] [IsAlgClosed 𝕜] {l q : ℕ} [hp : Fact l.Prime] [CharP 𝕜 l]
  [CharP (O 𝕜) l] {M : Type} {r : ℕ} (w : Setup 𝕜 q) (S : ConstWeights l 𝕜 M r)

/-- The points of the constant group over `Ω`. -/
abbrev CG (l : ℕ) [Fact l.Prime] (𝕜 M : Type) [Field 𝕜] (r : ℕ) := M × Fin r → WittVector l (O 𝕜)

/-- The coordinates: a site, a position and a Witt level. -/
abbrev CKey (M : Type) (r : ℕ) := (M × Fin r) × ℕ

/-- `g ↦ L(σ g)`. -/
def Fc : CG l 𝕜 M r →+ CG l 𝕜 M r :=
  AddMonoidHom.mk' (fun g i => Lop S w.world.c (fun k => WittVector.map w.σ.toRingHom (g k)) i) (by
    intro x y
    funext i
    have := Lop_add S w.world.c (fun k => WittVector.map w.σ.toRingHom (x k))
      (fun k => WittVector.map w.σ.toRingHom (y k)) i
    simp only [← map_add] at this
    exact this)

omit [IsAlgClosed 𝕜] [CharP 𝕜 l] [CharP (O 𝕜) l] in
theorem Fc_apply (g : CG l 𝕜 M r) (i : M × Fin r) :
    Fc w S g i = Lop S w.world.c (fun k => WittVector.map w.σ.toRingHom (g k)) i := rfl

/-- The coordinates of a point. -/
def ofG (g : CG l 𝕜 M r) : CKey M r → O 𝕜 := fun k => (g k.1).coeff k.2

/-- The point with given coordinates. -/
def toG (f : CKey M r → O 𝕜) : CG l 𝕜 M r := fun i => WittVector.mk l fun n => f (i, n)

omit [IsAlgClosed 𝕜] [CharP 𝕜 l] [CharP (O 𝕜) l] in
theorem of_to (f : CKey M r → O 𝕜) : ofG (toG (l := l) f) = f := by
  funext k
  exact congrFun (coeff_mk _ _) _

omit [IsAlgClosed 𝕜] [CharP 𝕜 l] [CharP (O 𝕜) l] in
theorem to_of (g : CG l 𝕜 M r) : toG (ofG g) = g := by
  funext i
  ext n
  exact congrFun (coeff_mk _ _) _

/-- The rank of a coordinate: level first, then position. -/
def crk (k : CKey M r) : ℕ := k.2 * r + k.1.2.val

theorem crk_level {k k' : CKey M r} (h : k.2 < k'.2) : crk k < crk k' := by
  unfold crk
  have h1 := k.1.2.isLt
  have h2 : (k.2 + 1) * r ≤ k'.2 * r := Nat.mul_le_mul_right r h
  rw [Nat.succ_mul] at h2
  omega

theorem crk_pred {i j : M × Fin r} (h : cpar i = some j) (n : ℕ) :
    crk (j, n) < crk (i, n) := by
  have := (cpar_some h).2
  simp only [crk]
  omega

theorem crk_lt_iff (k : CKey M r) : crk k < r ↔ k.2 = 0 := by
  have h1 := k.1.2.isLt
  constructor
  · intro h
    by_contra h0
    have : 1 * r ≤ k.2 * r := Nat.mul_le_mul_right r (Nat.one_le_iff_ne_zero.mpr h0)
    unfold crk at h
    omega
  · intro h
    unfold crk
    rw [h]
    omega

/-- Functions of a coordinate family that only depend on the coordinates of rank below `c`. -/
def lowDep (I X : Type) [CommRing X] (rk : I → ℕ) (c : ℕ) : Subring ((I → X) → X) where
  carrier := {φ | ∀ f f' : I → X, (∀ j, rk j < c → f j = f' j) → φ f = φ f'}
  mul_mem' := fun hx hy f f' h => by rw [Pi.mul_apply, Pi.mul_apply, hx f f' h, hy f f' h]
  one_mem' := fun _ _ _ => rfl
  add_mem' := fun hx hy f f' h => by rw [Pi.add_apply, Pi.add_apply, hx f f' h, hy f f' h]
  zero_mem' := fun _ _ _ => rfl
  neg_mem' := fun hx f f' h => by rw [Pi.neg_apply, Pi.neg_apply, hx f f' h]

omit [IsAlgClosed 𝕜] [CharP 𝕜 l] in
/-- The coordinate `k` of `L(σ f)`: a linear polynomial in `σ f_k` with leading coefficients
`ā^{ℓ^n}`, `b̄^{ℓ^n}`, plus a function of the lower coordinates. -/
theorem Fc_coord (k : CKey M r) : ∃ Q ∈ lowDep (CKey M r) (O 𝕜) crk (crk k), ∀ f,
    ofG (Fc w S (toG f)) k =
      w.world.c ((S.a k.1.2).coeff 0 ^ l ^ k.2) * w.σ (f k) +
        w.world.c ((S.b k.1.2).coeff 0 ^ l ^ k.2) * w.σ (f k) ^ l + Q f := by
  let y : (CKey M r → O 𝕜) → M × Fin r → WittVector l (O 𝕜) :=
    fun f i => WittVector.map w.σ.toRingHom (toG f i)
  have co : ∀ f i n, (y f i).coeff n = w.σ (f (i, n)) := by
    intro f i n
    change (WittVector.map w.σ.toRingHom (WittVector.mk l fun n => f (i, n))).coeff n = _
    rw [map_coeff, coeff_mk]
    rfl
  have cm : ∀ i n, crk (i, n) < crk k →
      (fun f => (y f i).coeff n) ∈ lowDep (CKey M r) (O 𝕜) crk (crk k) := by
    intro i n h f f' hf
    simp only [co]
    rw [hf _ h]
  have top := Lop_fun S (A := lowDep (CKey M r) (O 𝕜) crk (crk k)) w.world.c (fun c f f' _ => rfl)
    y 0 (fun n f f' _ => rfl) k.2 k.1 (fun i n hn => cm i n (crk_level hn))
    (fun j hj => cm j _ (crk_pred hj _))
  refine ⟨_, top, fun f => ?_⟩
  have e : ofG (Fc w S (toG f)) k = (0 + Lop S w.world.c (y f) k.1).coeff k.2 := by
    rw [zero_add]
    rfl
  simp only [e, co]
  ring

omit [IsAlgClosed 𝕜] [CharP 𝕜 l] in
/-- Solving `L(σ z) = y` with prescribed coordinates of rank below `cut`. -/
theorem Fc_solve (cut : ℕ) (x y : CKey M r → O 𝕜)
    (ok : ∀ k, crk k < cut → ofG (Fc w S (toG x)) k = y k) :
    ∃ z : CKey M r → O 𝕜, (∀ k, crk k < cut → z k = x k) ∧ Fc w S (toG z) = toG y := by
  have cn : ∀ {c : 𝕜} (n : ℕ), c ≠ 0 → w.world.c (c ^ n) ≠ 0 := fun n h =>
    (map_ne_zero w.world.c).mpr (pow_ne_zero n h)
  obtain ⟨z, h1, h2⟩ := triangular_onto crk (fun f => ofG (Fc w S (toG f))) (by
      intro k f f' h low
      obtain ⟨Q, hQ, e⟩ := Fc_coord w S k
      rw [e, e, h, hQ f f' low]) cut x y ok (by
      intro k _ f
      obtain ⟨Q, hQ, e⟩ := Fc_coord w S k
      obtain ⟨a, ha⟩ := scalar_onto (l := l) _ _ (cn (l ^ k.2) (S.a0 k.1.2))
        (cn (l ^ k.2) (S.b0 k.1.2)) (y k - Q f)
      refine ⟨w.σ.symm a, fun z hz low => ?_⟩
      rw [e, hz, w.σ.apply_symm_apply, ha, hQ z f low, sub_add_cancel])
  refine ⟨z, h1, ?_⟩
  rw [← to_of (Fc w S (toG z)), h2]

end Points

end CandidateII.Mixed
