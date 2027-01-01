import CandidateII.Local.Moore
import CandidateII.Local.FiniteEachBlock

/-!
# The change of coordinates by the Witt matrix `[M]` is a polynomial automorphism (Article II, before Lemma 3.4)

Printed text: the entries of the Moore matrix `M` are lifted by `[·]` and act on the `V`-factor of each reduced Witt
column; the resulting polynomial group automorphism commutes with `σ`, and the transformed maps keep their names. So the
maps `L` and `Φ` of Lemma 3.4 are the maps after this change. `k = C(x)` is `RatFunc C`.

* `changePoly g a gp M`: the polynomials `m_k` of `[M]`, with coefficients in `C`. Their values are `wittChange`
  (`changePoly_eval`).
* `change_inverse`: there are inverse polynomials; they and the `m_k` send scalar coordinates to scalar coordinates.
* `wittChange_plus`, `wittChange_sigma`: `[M]` is additive for the Witt sum of `G` and commutes with `σ`.
* `conj m Q p`: the coordinates of `m ∘ p ∘ Q`. If `Q` is inverse to `m`, this is the map `p` after the change `m`.
* `change_each_block`: the change for a finite family of systems, as one polynomial automorphism.
* `maps_finite_changed`, `fibre_isomorphism_changed`: **Lemma 3.4**, finiteness and the polynomial isomorphism of the
  positive orders, for the transformed `Φ` and `L`.
* `scalar_row_polynomial`, `positive_row_polynomial`: **Lemma 3.4, rows**, for the transformed maps, as an equality of
  polynomials: the row is its main terms plus a polynomial in the preceding variables.

Difference: none. No external input.
-/

set_option autoImplicit false

noncomputable section
namespace CandidateII.Local
open II105 II106 II150 II151 II153 II154 II155 II156 II119 II159 II161 II162 II164 II166 II169
open II108 hiding idx
open II157 hiding col
open II168 hiding mix move
open Finset MvPolynomial
open CandidateII.Joint.Long (NonzeroWeights)
open scoped Classical

/-! ## Conjugation by a polynomial automorphism -/

section Conj
variable {F ι : Type} [Field F]

theorem aeval_aeval' (p r : ι → MvPolynomial ι F) (P : MvPolynomial ι F) :
    aeval p (aeval r P) = aeval (fun i => aeval p (r i)) P := by
  have h : (aeval p).comp (aeval r) = aeval (R := F) fun i => aeval p (r i) :=
    MvPolynomial.algHom_ext fun i => by rw [AlgHom.comp_apply, aeval_X, aeval_X]
  exact DFunLike.congr_fun h P

/-- Inverse polynomials, in both orders. -/
def Inverse (m Q : ι → MvPolynomial ι F) : Prop := (∀ k, aeval m (Q k) = X k) ∧ ∀ k, aeval Q (m k) = X k

/-- Every `m k` contains only variables of the same kind, scalar or not, as `k`. -/
def Respects (z : ι → Prop) (m : ι → MvPolynomial ι F) : Prop :=
  ∀ k, m k ∈ Algebra.adjoin F (X '' {i | z i ↔ z k})

theorem Inverse.left {m Q : ι → MvPolynomial ι F} (h : Inverse m Q) (P : MvPolynomial ι F) :
    aeval m (aeval Q P) = P := by
  rw [aeval_aeval', funext h.1]
  exact aeval_X_left_apply P

theorem Inverse.right {m Q : ι → MvPolynomial ι F} (h : Inverse m Q) (P : MvPolynomial ι F) :
    aeval Q (aeval m P) = P := by
  rw [aeval_aeval', funext h.2]
  exact aeval_X_left_apply P

/-- Two substitutions that agree on the variables of a polynomial have the same value there. -/
theorem aeval_congr_mem {A : Type} [CommRing A] [Algebra F A] {T : Set ι} {P : MvPolynomial ι F}
    (hP : P ∈ Algebra.adjoin F (X '' T)) (p r : ι → A) (h : ∀ i ∈ T, p i = r i) : aeval p P = aeval r P := by
  refine AlgHom.adjoin_le_equalizer (aeval (R := F) p) (aeval r) ?_ hP
  rintro _ ⟨i, hi, rfl⟩
  rw [aeval_X, aeval_X, h i hi]

/-- The coordinates of the map `m ∘ p ∘ Q`. -/
def conj (m Q p : ι → MvPolynomial ι F) (k : ι) : MvPolynomial ι F := aeval Q (aeval p (m k))

theorem aeval_conj (m Q p : ι → MvPolynomial ι F) (P : MvPolynomial ι F) :
    aeval (conj m Q p) P = aeval Q (aeval p (aeval m P)) := by
  rw [aeval_aeval' p m, aeval_aeval' Q]
  rfl

/-- At the point `m(x)` the map `conj m Q p` has the value `m(p(x))`. -/
theorem conj_eval {A : Type} [CommRing A] (φ : F →+* A) {m Q : ι → MvPolynomial ι F} (h : Inverse m Q)
    (p : ι → MvPolynomial ι F) (x : ι → A) (k : ι) :
    eval₂Hom φ (fun i => eval₂Hom φ x (m i)) (conj m Q p k) =
      eval₂Hom φ (fun i => eval₂Hom φ x (p i)) (m k) := by
  have c (y : ι → A) (r : ι → MvPolynomial ι F) (P : MvPolynomial ι F) :
      eval₂Hom φ y (aeval r P) = eval₂Hom φ (fun i => eval₂Hom φ y (r i)) P := by
    have e : (eval₂Hom φ y).comp (aeval r).toRingHom = eval₂Hom φ fun i => eval₂Hom φ y (r i) := by
      refine MvPolynomial.ringHom_ext (fun a => ?_) fun i => ?_
      · simp
      · simp
    exact DFunLike.congr_fun e P
  have e : (fun i => eval₂Hom φ (fun i => eval₂Hom φ x (m i)) (Q i)) = x := by
    funext i
    rw [← c, h.1, eval₂Hom_X']
  rw [conj, c, e, c]

theorem conj_finite {m Q : ι → MvPolynomial ι F} (h : Inverse m Q) {p : ι → MvPolynomial ι F}
    (hp : (aeval (R := F) p).toRingHom.Finite) : (aeval (R := F) (conj m Q p)).toRingHom.Finite := by
  have e : (aeval (R := F) (conj m Q p)).toRingHom =
      (aeval (R := F) Q).toRingHom.comp ((aeval (R := F) p).toRingHom.comp (aeval (R := F) m).toRingHom) :=
    RingHom.ext fun P => aeval_conj m Q p P
  rw [e]
  exact (RingHom.Finite.of_surjective _ fun P => ⟨aeval m P, h.right P⟩).comp
    (hp.comp (RingHom.Finite.of_surjective _ fun P => ⟨aeval Q P, h.left P⟩))

theorem conj_inverse {m Q : ι → MvPolynomial ι F} (h : Inverse m Q) {p H : ι → MvPolynomial ι F} (hp : Inverse p H) :
    Inverse (conj m Q p) (conj m Q H) := by
  refine ⟨fun k => ?_, fun k => ?_⟩
  · rw [aeval_conj, conj, h.left, hp.left]
    exact h.2 k
  · rw [aeval_conj, conj, h.left, hp.right]
    exact h.2 k

/-- Keeping the scalar variables commutes with the change. -/
theorem conj_keep {m Q : ι → MvPolynomial ι F} (h : Inverse m Q) (z : ι → Prop) [DecidablePred z]
    (hm : Respects z m)
    (p : ι → MvPolynomial ι F) :
    conj m Q (fun k => if z k then X k else p k) = fun k => if z k then X k else conj m Q p k := by
  funext k
  by_cases hk : z k
  · rw [ite_eq_left hk, conj, aeval_congr_mem (hm k) _ X fun i hi => ite_eq_left (hi.mpr hk), aeval_X_left_apply]
    exact h.2 k
  · rw [ite_eq_right hk, conj, aeval_congr_mem (hm k) _ p fun i hi => ite_eq_right fun e => hk (hi.mp e)]
    rfl

end Conj

/-! ## Witt vectors over a subring -/

theorem lift_witt {l : ℕ} [Fact l.Prime] {A : Type} [CommRing A] (S : Subring A) (W : WittVector l A)
    (h : ∀ e, W.coeff e ∈ S) : ∃ W' : WittVector l S, WittVector.map S.subtype W' = W :=
  ⟨WittVector.mk l fun e => ⟨W.coeff e, h e⟩, by ext e; rfl⟩

theorem sum_mem_witt {l : ℕ} [Fact l.Prime] {A κ : Type} [CommRing A] [Fintype κ] (S : Subring A)
    (W W' : κ → WittVector l A) (h : ∀ v e, (W v).coeff e ∈ S) (h' : ∀ v e, (W' v).coeff e ∈ S) (n : ℕ) :
    (∑ v, W v * W' v).coeff n ∈ S := by
  choose U hU using fun v => lift_witt S (W v) (h v)
  choose U' hU' using fun v => lift_witt S (W' v) (h' v)
  have e : ∑ v, W v * W' v = WittVector.map S.subtype (∑ v, U v * U' v) := by
    rw [map_sum]
    exact sum_congr rfl fun v _ => by rw [map_mul, hU, hU']
  rw [e, WittVector.map_coeff]
  exact ((∑ v, U v * U' v).coeff n).property

variable {K L : Type} [Field K] [CharZero K] [NormedField L]
    {l q m M J : ℕ} [hp : Fact l.Prime] [NormedAlgebra ℚ_[l] L]
    {j : K →+* L} {I : Type} {G : I → Type} {N : I → Set (K × K)}
    {t : Data l q I G} {u : Fin m → Index q G N}
    {T : Tags N G} {d : Pair l j T J} {C : Type} [Field C] [Algebra (ZMod l) C]

section Change
variable (g : Grid t j u M J) (a : Model t d) (gp : g.par = a.par)

/-- The action of the matrix `[M]` over any ring. -/
def changeOver {A : Type} [CommRing A] (B : Mat d A) (x : Key g → A) (k : Key g) : A :=
  (∑ v, WittVector.teichmuller l (B (idx g a gp k) v) *
    vec g.columns x (shift g a gp (col g.columns k) v)).coeff (lev g.columns k)

theorem changeOver_map {A A' : Type} [CommRing A] [CommRing A'] (φ : A →+* A') (B : Mat d A) (x : Key g → A)
    (k : Key g) : φ (changeOver g a gp B x k) = changeOver g a gp (B.map φ) (φ ∘ x) k := by
  rw [changeOver, ← WittVector.map_coeff, map_sum]
  simp only [map_mul, WittVector.map_teichmuller, vecMap]
  rfl

/-- The contribution of the lower levels. -/
def lowPart {A : Type} [CommRing A] (B : Mat d A) (x : Key g → A) (k : Key g) : A :=
  (∑ v, WittVector.teichmuller l (B (idx g a gp k) v) *
    II121.low (lev g.columns k) (vec g.columns x (shift g a gp (col g.columns k) v))).coeff (lev g.columns k)

theorem changeOver_eq {A : Type} [CommRing A] (B : Mat d A) (x : Key g → A) (k : Key g) :
    changeOver g a gp B x k =
      ∑ v, B (idx g a gp k) v ^ l ^ lev g.columns k * x (move g a gp k v) + lowPart g a gp B x k := by
  rw [changeOver, II121.row, lowPart]
  congr 1
  refine sum_congr rfl fun v _ => ?_
  have e := vec_at g x (move g a gp k v)
  rw [col_move, lev_move] at e
  rw [WittVector.ghostComponent_teichmuller, e]

/-- The lower levels enter through a polynomial in variables of the same order. -/
theorem lowPart_mem {A : Type} [CommRing A] (S : Subring A) (B : Mat d A) (hB : ∀ i v, B i v ∈ S) (x : Key g → A)
    (k : Key g) (h : ∀ b, lev g.columns b < lev g.columns k →
      g.columns.order (col g.columns b) = g.columns.order (col g.columns k) → x b ∈ S) : lowPart g a gp B x k ∈ S := by
  refine sum_mem_witt S _ _ (fun v e => ?_) (fun v e => ?_) _
  · rcases Nat.eq_zero_or_pos e with rfl | he
    · rw [WittVector.teichmuller_coeff_zero]
      exact hB _ _
    · rw [WittVector.teichmuller_coeff_pos _ _ _ he]
      exact S.zero_mem
  · simp only [II121.low, WittVector.coeff_mk]
    split
    · next he =>
      simp only [vec, WittVector.coeff_mk]
      split
      · refine h _ ?_ ?_
        · rw [lev, Equiv.apply_symm_apply]
          exact he
        · rw [II169.col, Equiv.apply_symm_apply]
          exact (sib_fields g a gp _ _).2.2.1
      · exact S.zero_mem
    · exact S.zero_mem

/-- The constants of `k[Y]`. -/
def constRing (C : Type) [Field C] (ι : Type) : C →+* MvPolynomial ι (RatFunc C) :=
  (MvPolynomial.C (σ := ι)).comp RatFunc.C

/-- The polynomials `m_k` of the change by `[M]`. -/
def changePoly (B : Mat d C) (k : Key g) : MvPolynomial (Key g) (RatFunc C) :=
  changeOver g a gp (B.map (constRing C (Key g))) X k

omit [CharZero K] [Algebra (ZMod l) C] in
theorem constRing_mem {ι : Type} (S : Subalgebra (RatFunc C) (MvPolynomial ι (RatFunc C))) (c : C) :
    constRing C ι c ∈ S := S.algebraMap_mem _

omit [Algebra (ZMod l) C] in
/-- `m_k` contains only variables of the order of `k`. -/
theorem changePoly_mem (B : Mat d C) (k : Key g) : changePoly g a gp B k ∈ Algebra.adjoin (RatFunc C)
    (X '' {i : Key g | g.columns.order (col g.columns i) = g.columns.order (col g.columns k)}) := by
  set S := Algebra.adjoin (RatFunc C)
    (X '' {i : Key g | g.columns.order (col g.columns i) = g.columns.order (col g.columns k)} :
      Set (MvPolynomial (Key g) (RatFunc C))) with hS
  have hX (i : Key g) (hi : g.columns.order (col g.columns i) = g.columns.order (col g.columns k)) : X i ∈ S :=
    Algebra.subset_adjoin ⟨i, hi, rfl⟩
  rw [changePoly, changeOver_eq]
  refine S.add_mem (S.sum_mem fun v _ => S.mul_mem (S.pow_mem (constRing_mem S _) _) (hX _ (order_move g a gp k v))) ?_
  exact lowPart_mem g a gp S.toSubring _ (fun i v => constRing_mem S _) X k fun b _ hb => hX b hb

omit [Algebra (ZMod l) C] in
/-- Each variable is a polynomial in the `m_i` of the same order. -/
theorem variable_mem (B : Mat d C) (D : ℕ → Mat d C)
    (inv : ∀ n, D n * (Matrix.of fun i v => B i v ^ l ^ n) = 1) (k : Key g) :
    (X k : MvPolynomial (Key g) (RatFunc C)) ∈ Algebra.adjoin (RatFunc C) (changePoly g a gp B ''
      {i : Key g | g.columns.order (col g.columns i) = g.columns.order (col g.columns k)}) := by
  set S := Algebra.adjoin (RatFunc C) (changePoly g a gp B ''
    {i : Key g | g.columns.order (col g.columns i) = g.columns.order (col g.columns k)}) with hS
  have H : ∀ n, ∀ i, lev g.columns i = n → g.columns.order (col g.columns i) = g.columns.order (col g.columns k) →
      (X i : MvPolynomial (Key g) (RatFunc C)) ∈ S := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro i hn ho
      let φ := constRing C (Key g)
      have row (v : V d) : ∑ v', φ (B v v') ^ l ^ n * (X (move g a gp i v') : MvPolynomial (Key g) (RatFunc C)) ∈ S := by
        have e := changeOver_eq g a gp (B.map φ) (X : Key g → MvPolynomial (Key g) (RatFunc C)) (move g a gp i v)
        simp only [idx_move, lev_move, move_move, Matrix.map_apply, hn] at e
        rw [← sub_eq_iff_eq_add] at e
        rw [← e]
        refine S.sub_mem (Algebra.subset_adjoin ⟨move g a gp i v, (order_move g a gp i v).trans ho, rfl⟩) ?_
        refine lowPart_mem g a gp S.toSubring _ (fun i v => constRing_mem S _) X _ fun b hl hb => ?_
        rw [lev_move, hn] at hl
        exact ih _ hl b rfl (hb.trans ((order_move g a gp i v).trans ho))
      have e : (X i : MvPolynomial (Key g) (RatFunc C)) = ∑ v, φ (D n (idx g a gp i) v) *
          ∑ v', φ (B v v') ^ l ^ n * X (move g a gp i v') := by
        simp only [mul_sum, ← mul_assoc]
        rw [sum_comm]
        simp only [← sum_mul]
        have one (v' : V d) : ∑ v, φ (D n (idx g a gp i) v) * φ (B v v') ^ l ^ n =
            if idx g a gp i = v' then 1 else 0 := by
          have h := congrArg φ (congrFun (congrFun (inv n) (idx g a gp i)) v')
          rw [Matrix.mul_apply, map_sum, Matrix.one_apply] at h
          simp only [map_mul, Matrix.of_apply, map_pow] at h
          rw [h]
          split <;> simp
        simp only [one, ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ, ite_true]
        rw [move_self]
      rw [e]
      exact S.sum_mem fun v _ => S.mul_mem (constRing_mem S _) (row v)
  exact H _ k rfl rfl

omit [Algebra (ZMod l) C] in
/-- **`[M]` is a polynomial automorphism** whose inverse is given by polynomials; both respect the order of a variable,
in particular the scalar coordinates. -/
theorem change_inverse (B : Mat d C) (D : ℕ → Mat d C) (inv : ∀ n, D n * (Matrix.of fun i v => B i v ^ l ^ n) = 1) :
    ∃ Q : Key g → MvPolynomial (Key g) (RatFunc C), Inverse (changePoly g a gp B) Q ∧
      ∀ k, Q k ∈ Algebra.adjoin (RatFunc C)
        (X '' {i : Key g | g.columns.order (col g.columns i) = g.columns.order (col g.columns k)}) := by
  obtain ⟨Q, h1, h2⟩ := polynomial_inverse (changePoly g a gp B) fun k =>
    Algebra.adjoin_mono (Set.image_subset_range _ _) (variable_mem g a gp B D inv k)
  refine ⟨Q, ⟨h1, h2⟩, fun k => ?_⟩
  have h3 : aeval Q (X k : MvPolynomial (Key g) (RatFunc C)) ∈ (Algebra.adjoin (RatFunc C) (changePoly g a gp B ''
      {i : Key g | g.columns.order (col g.columns i) = g.columns.order (col g.columns k)})).map
        (aeval (R := RatFunc C) Q) := Subalgebra.mem_map.mpr ⟨_, variable_mem g a gp B D inv k, rfl⟩
  rw [AlgHom.map_adjoin, aeval_X] at h3
  refine Algebra.adjoin_mono ?_ h3
  rintro _ ⟨_, ⟨i, hi, rfl⟩, rfl⟩
  exact ⟨i, hi, (h2 i).symm⟩

variable {w : Setup C q} (f : Frame d w)

/-- `M` is a matrix over `C` that gives the frame `f`. -/
def IsMatrixOf (B : Mat d C) : Prop := ∀ i v, f.B 0 i v = w.world.c (B i v)

/-- The values of the polynomials `m_k` are `wittChange`. -/
theorem changePoly_eval {B : Mat d C} (hB : IsMatrixOf f B) (x : Key g → O C) (k : Key g) :
    eval₂Hom (II155.i C) x (changePoly g a gp B k) = wittChange g a gp f x k := by
  rw [changePoly, changeOver_map]
  have e1 : (B.map (constRing C (Key g))).map (eval₂Hom (II155.i C) x) = f.B 0 := by
    ext i v
    rw [hB i v]
    exact eval₂Hom_C _ _ _
  have e2 : (eval₂Hom (II155.i C) x ∘ X : Key g → O C) = x := funext fun i => eval₂Hom_X' _ _ _
  rw [e1, e2]
  rfl

/-- The inverse matrices exist over `C`. -/
theorem matrix_inverse (pw : Frame.Powers f) {B : Mat d C} (hB : IsMatrixOf f B) :
    ∃ D : ℕ → Mat d C, ∀ n, D n * (Matrix.of fun i v => B i v ^ l ^ n) = 1 := by
  have unit (n : ℕ) : IsUnit (Matrix.of fun i v => B i v ^ l ^ n : Mat d C).det := by
    have e : (Matrix.of fun i v => B i v ^ l ^ n : Mat d C).map w.world.c = f.B n := by
      ext i v
      rw [pw n i v, hB i v, ← map_pow]
      rfl
    have h : (f.B n).det ≠ 0 := by
      intro h0
      have := congrArg Matrix.det (f.inv n)
      rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at this
      exact zero_ne_one this
    rw [← e] at h
    have h2 := RingHom.map_det w.world.c (Matrix.of fun i v => B i v ^ l ^ n : Mat d C)
    refine isUnit_iff_ne_zero.mpr fun h0 => h ?_
    rw [h0, map_zero] at h2
    exact h2.symm
  exact ⟨fun n => (Matrix.of fun i v => B i v ^ l ^ n)⁻¹, fun n => Matrix.nonsing_inv_mul _ (unit n)⟩

/-- **`[M]` is additive** for the Witt sum of `G`. -/
theorem wittChange_plus (x y : Key g → O C) :
    wittChange g a gp f (plus g.columns x y) = plus g.columns (wittChange g a gp f x) (wittChange g a gp f y) := by
  have row (z : Key g → O C) (W : Fin g.columns.count → WittVector l (O C))
      (h : ∀ i, WittVector.truncate (g.columns.len i) (vec g.columns z i) = WittVector.truncate (g.columns.len i) (W i))
      (i : Fin g.columns.count) (c : V d → O C) :
      WittVector.truncate (g.columns.len i)
          (∑ v, WittVector.teichmuller l (c v) * vec g.columns z (shift g a gp i v)) =
        WittVector.truncate (g.columns.len i) (∑ v, WittVector.teichmuller l (c v) * W (shift g a gp i v)) := by
    simp only [map_sum, map_mul]
    refine sum_congr rfl fun v _ => ?_
    have e := h (shift g a gp i v)
    have hl : g.columns.len (shift g a gp i v) = g.columns.len i := (sib_fields g a gp _ _).2.2.2.1
    rw [hl] at e
    rw [e]
  have coe (k : Key g) {W W' : WittVector l (O C)} (h : WittVector.truncate (g.columns.len (col g.columns k)) W =
      WittVector.truncate (g.columns.len (col g.columns k)) W') :
      W.coeff (lev g.columns k) = W'.coeff (lev g.columns k) := by
    have D := congrArg (TruncatedWittVector.coeff (g.columns.index k).2) h
    rwa [WittVector.coeff_truncate, WittVector.coeff_truncate] at D
  -- the columns of `[M] z`
  have out (z : Key g → O C) (k : Key g) :
      WittVector.truncate (g.columns.len (col g.columns k)) (vec g.columns (wittChange g a gp f z) (col g.columns k)) =
        WittVector.truncate (g.columns.len (col g.columns k)) (∑ v, WittVector.teichmuller l (f.B 0 (idx g a gp k) v) *
          vec g.columns z (shift g a gp (col g.columns k) v)) := by
    have e := truncCoords g.columns (fun i => ∑ v, WittVector.teichmuller l
      (f.B 0 (II159.pos g a gp i).1 v) * vec g.columns z (shift g a gp i v)) (col g.columns k)
    exact e
  funext k
  have h1 : wittChange g a gp f (plus g.columns x y) k = (∑ v, WittVector.teichmuller l (f.B 0 (idx g a gp k) v) *
      (vec g.columns x (shift g a gp (col g.columns k) v) + vec g.columns y (shift g a gp (col g.columns k) v))).coeff
        (lev g.columns k) :=
    coe k (row _ (fun i => vec g.columns x i + vec g.columns y i)
      (fun i => truncCoords g.columns (fun i => vec g.columns x i + vec g.columns y i) i) _ _)
  rw [h1]
  refine coe k ?_
  rw [map_add, out x k, out y k, ← map_add, ← sum_add_distrib]
  simp only [mul_add]

/-- **`[M]` commutes with `σ`.** -/
theorem wittChange_sigma (x : Key g → O C) : wittChange g a gp f (w.σ ∘ x) = w.σ ∘ wittChange g a gp f x := by
  funext k
  have e := changeOver_map g a gp w.σ.toRingHom (f.B 0) x k
  have e1 : (f.B 0).map w.σ.toRingHom = f.B 0 := by
    ext i v
    exact f.fix 0 i v
  rw [e1] at e
  exact e.symm

end Change

/-! ## The transformed maps, for all the blocks -/

section Blocks
variable {w : Setup C q} {β : Type} (S : β → BlockSystem t j N C w)

/-- `P` is the change by the Moore matrices of the blocks, and `Q` its inverse. -/
structure IsChange (f : ∀ b, Frame (S b).d w) (P Q : Var S → MvPolynomial (Var S) (RatFunc C)) : Prop where
  /-- in each block the matrix is the Moore matrix `(η_i^{ℓ^k})`, lifted to Witt vectors -/
  powers : ∀ b, Frame.Powers (f b)
  moore : ∀ b, ∃ η : V (S b).d → C, ∀ i k, (f b).B 0 i k = w.world.c (η i ^ l ^ k.val)
  /-- the polynomials have the values of `[M]` on the points over `Ω` -/
  value : ∀ (x : Var S → O C) (z : Var S), eval₂Hom (II155.i C) x (P z) =
    wittChange (S z.1).g (S z.1).a (S z.1).gp (f z.1) (fun i => x ⟨z.1, i⟩) z.2
  inverse : Inverse P Q
  scalar : Respects (fun z => orderOf S z = 0) P
  scalar_inverse : Respects (fun z => orderOf S z = 0) Q

/-- The change by `[M]` in all the blocks is a polynomial automorphism that respects the scalar coordinates. -/
theorem change_each_block [CharP C l] [IsAlgClosed C] : ∃ f P Q, IsChange S f P Q := by
  choose f pw η hη using fun b => moore_frame (S b).d w
  let B (b : β) : Mat (S b).d C := Matrix.of fun i k => η b i ^ l ^ k.val
  have hB (b : β) : IsMatrixOf (f b) (B b) := hη b
  choose D hD using fun b => matrix_inverse (f b) (pw b) (hB b)
  choose Q hQ hs using fun b => change_inverse (S b).g (S b).a (S b).gp (B b) (D b) (hD b)
  have up (z : Var S) {P : MvPolynomial (Fin (S z.1).g.columns.dim) (RatFunc C)}
      (h : P ∈ Algebra.adjoin (RatFunc C) (X '' {i | (S z.1).g.columns.order (II169.col (S z.1).g.columns i) =
        (S z.1).g.columns.order (II169.col (S z.1).g.columns z.2)})) :
      rename (Sigma.mk z.1) P ∈ Algebra.adjoin (RatFunc C)
        (X '' {i : Var S | orderOf S i = 0 ↔ orderOf S z = 0}) := by
    have h3 : rename (Sigma.mk z.1 : _ → Var S) P ∈ (Algebra.adjoin (RatFunc C)
        (X '' {i | (S z.1).g.columns.order (II169.col (S z.1).g.columns i) =
          (S z.1).g.columns.order (II169.col (S z.1).g.columns z.2)})).map
            (rename (R := RatFunc C) (Sigma.mk z.1 : _ → Var S)) := Subalgebra.mem_map.mpr ⟨_, h, rfl⟩
    rw [AlgHom.map_adjoin] at h3
    refine Algebra.adjoin_mono ?_ h3
    rintro _ ⟨_, ⟨i, hi, rfl⟩, rfl⟩
    refine ⟨⟨z.1, i⟩, ?_, (rename_X _ _).symm⟩
    have e : orderOf S ⟨z.1, i⟩ = orderOf S z := hi
    exact iff_of_eq (congrArg (· = 0) e)
  refine ⟨f, productMap fun b => changePoly (S b).g (S b).a (S b).gp (B b), productMap Q, pw, fun b => ⟨η b, hη b⟩,
    fun x z => ?_, ⟨fun z => ?_, fun z => ?_⟩, fun z => up z (changePoly_mem _ _ _ _ _), fun z => up z (hs z.1 z.2)⟩
  · exact (eval₂Hom_rename _ _ _ _).trans (changePoly_eval _ _ _ (f z.1) (hB z.1) _ _)
  · rw [productMap, aeval_productMap, (hQ z.1).1, rename_X]
  · rw [productMap, aeval_productMap, (hQ z.1).2, rename_X]

variable {S} {f : ∀ b, Frame (S b).d w} {P Q : Var S → MvPolynomial (Var S) (RatFunc C)}

/-- The transformed `Φ` has at `[M] x` the value `[M] Φ(x)`; the same for the transformed `L`. -/
theorem changed_value (h : IsChange S f P Q) (x : Var S → O C) (z : Var S) :
    eval₂Hom (II155.i C) (fun i => eval₂Hom (II155.i C) x (P i)) (conj P Q (coordsEach S) z) =
        eval₂Hom (II155.i C) (phiEach S x) (P z) ∧
      eval₂Hom (II155.i C) (fun i => eval₂Hom (II155.i C) x (P i)) (conj P Q (linearCoordsEach S) z) =
        eval₂Hom (II155.i C) (linearEach S x) (P z) :=
  ⟨conj_eval _ h.inverse _ x z, conj_eval _ h.inverse _ x z⟩

variable [CharP C l]

/-- **Lemma 3.4, finiteness**, for the transformed maps `Φ` and `L` and all the blocks. -/
theorem maps_finite_changed [Finite β] (h : IsChange S f P Q) (cop : Nat.Coprime q l) (hab : NonzeroWeights C t) :
    (aeval (R := RatFunc C) (conj P Q (coordsEach S))).toRingHom.Finite ∧
      (aeval (R := RatFunc C) (conj P Q (linearCoordsEach S))).toRingHom.Finite :=
  ⟨conj_finite h.inverse (maps_finite_each_block S cop hab).1, conj_finite h.inverse (maps_finite_each_block S cop hab).2⟩

/-- **Lemma 3.4, the polynomial isomorphism of the positive orders**, for the transformed maps `Φ` and `L`: with the
scalar variables kept as inputs, the map is a polynomial automorphism of the affine space over `k`. -/
theorem fibre_isomorphism_changed (h : IsChange S f P Q) (cop : Nat.Coprime q l) (hab : NonzeroWeights C t) :
    (∃ H, Inverse (fibreMapEach S (conj P Q (coordsEach S))) H) ∧
      ∃ H, Inverse (fibreMapEach S (conj P Q (linearCoordsEach S))) H := by
  have e (p : Var S → MvPolynomial (Var S) (RatFunc C)) :
      conj P Q (fibreMapEach S p) = fibreMapEach S (conj P Q p) := by
    unfold fibreMapEach
    exact conj_keep h.inverse (fun z => orderOf S z = 0) h.scalar p
  obtain ⟨⟨H, h1⟩, H', h2⟩ := fibre_isomorphism_each_block S cop hab
  refine ⟨⟨conj P Q H, ?_⟩, conj P Q H', ?_⟩
  · rw [← e]
    exact conj_inverse h.inverse h1
  · rw [← e]
    exact conj_inverse h.inverse h2

end Blocks

/-! ## The rows as polynomials -/

section Rows
variable (g : Grid t j u M J) (a : Model t d) (gp : g.par = a.par) (r : LocalRows C g.columns.dim)
    (rep : Represents g a gp r) {w : Setup C q} (f : Frame d w)

/-- The element `P̄_c(x^m)` of `k` at the site of a coordinate. -/
def siteElement (C : Type) [Field C] (P : I → Polynomial ℚ) (k : Key g) : RatFunc C :=
  wt C (g.columns.site (col g.columns k)) (P (g.columns.block (col g.columns k)).1)

/-- A polynomial whose values depend only on some of the variables is a polynomial in these variables. -/
theorem mem_of_values {ι : Type} (P : MvPolynomial ι (RatFunc C)) (A : Set ι)
    (h : ∀ x y : ι → O C, (∀ i ∈ A, x i = y i) → eval₂Hom (II155.i C) x P = eval₂Hom (II155.i C) y P) :
    P ∈ Algebra.adjoin (RatFunc C) (X '' A) := by
  let c : ι → MvPolynomial ι (RatFunc C) := fun i => if i ∈ A then X i else 0
  have e : P = aeval c P := by
    refine MvPolynomial.map_injective (II155.i C) (II155.i C).injective (MvPolynomial.funext fun x => ?_)
    have v (x : ι → O C) (P : MvPolynomial ι (RatFunc C)) : eval x (MvPolynomial.map (II155.i C) P) =
        eval₂Hom (II155.i C) x P := eval_map _ _ _
    have s : (eval₂Hom (II155.i C) x).comp (aeval c).toRingHom =
        eval₂Hom (II155.i C) fun i => if i ∈ A then x i else 0 := by
      refine MvPolynomial.ringHom_ext (fun b => ?_) fun i => ?_
      · simp
      · simp only [c, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X, eval₂Hom_X']
        split <;> simp
    rw [v, v]
    refine (h x (fun i => if i ∈ A then x i else 0) fun i hi => (ite_eq_left hi).symm).trans ?_
    exact (DFunLike.congr_fun s P).symm
  rw [e]
  have h1 : aeval c P ∈ Algebra.adjoin (RatFunc C) (Set.range c) := by
    rw [Algebra.adjoin_range_eq_range_aeval]
    exact ⟨P, rfl⟩
  refine Algebra.adjoin_le ?_ h1
  rintro _ ⟨i, rfl⟩
  by_cases hi : i ∈ A
  · simp only [c, ite_eq_left hi]
    exact Algebra.subset_adjoin ⟨i, hi, rfl⟩
  · simp only [c, ite_eq_right hi]
    exact Subalgebra.zero_mem _

variable {B : Mat d C} {Q : Key g → MvPolynomial (Key g) (RatFunc C)}

/-- The values of the transformed maps. -/
theorem conj_value (hB : IsMatrixOf f B) (inv : Inverse (changePoly g a gp B) Q) (y : Key g → O C) (k : Key g) :
    ∃ x, wittChange g a gp f x = y ∧
      eval₂Hom (II155.i C) y (conj (changePoly g a gp B) Q r.coords k) =
        wittChange g a gp f (act (II155.i C) r x) k ∧
      eval₂Hom (II155.i C) y (conj (changePoly g a gp B) Q (linearCoords g r) k) =
        wittChange g a gp f (linearMap g r w x) k := by
  let x : Key g → O C := fun i => eval₂Hom (II155.i C) y (Q i)
  have hx : (fun i => eval₂Hom (II155.i C) x (changePoly g a gp B i)) = y := by
    funext i
    have e := conj_eval (II155.i C) (m := Q) (Q := changePoly g a gp B) ⟨inv.2, inv.1⟩ X y i
    have e1 : conj Q (changePoly g a gp B) X i = X i := by
      rw [conj, aeval_X_left_apply]
      exact inv.1 i
    have c : eval₂Hom (II155.i C) y (aeval Q (changePoly g a gp B i)) =
        eval₂Hom (II155.i C) x (changePoly g a gp B i) := by
      have s : (eval₂Hom (II155.i C) y).comp (aeval Q).toRingHom = eval₂Hom (II155.i C) x := by
        refine MvPolynomial.ringHom_ext (fun b => ?_) fun i => ?_
        · simp
        · simp [x]
      exact DFunLike.congr_fun s _
    rw [← c, inv.2, eval₂Hom_X']
  have hx' : wittChange g a gp f x = y := by
    rw [← hx]
    exact funext fun i => (changePoly_eval g a gp f hB x i).symm
  refine ⟨x, hx', ?_, ?_⟩
  · have e := conj_eval (II155.i C) inv r.coords x k
    rw [hx] at e
    exact e.trans (changePoly_eval g a gp f hB _ k)
  · have e := conj_eval (II155.i C) inv (linearCoords g r) x k
    rw [hx] at e
    refine e.trans ((changePoly_eval g a gp f hB _ k).trans ?_)
    exact congrArg (fun z => wittChange g a gp f z k) (funext fun i => linearCoords_eval g r w x i)

variable [CharP C l] [CharP (O C) l]

include rep in
/-- **Lemma 3.4, scalar rows**, as polynomials. For `j = 0` at `k`, the row `k` of the transformed `L`, and of `Φ`, is
`a^{ℓ^s} Y_{ν,l,s} + b^{ℓ^s} Y_{ν,l,s}^ℓ + d_0^{ℓ^s} Y_{ν,l-1,s}` plus a polynomial in the scalar variables of lower
level. -/
theorem scalar_row_polynomial (pw : Frame.Powers f) (hB : IsMatrixOf f B) (inv : Inverse (changePoly g a gp B) Q)
    (k : Key g) (hk : g.columns.order (col g.columns k) = 0) (p : Key g → MvPolynomial (Key g) (RatFunc C))
    (hp : p = r.coords ∨ p = linearCoords g r) :
    conj (changePoly g a gp B) Q p k -
        (MvPolynomial.C (siteElement g C t.A k ^ l ^ lev g.columns k) * X k +
          MvPolynomial.C (siteElement g C t.B k ^ l ^ lev g.columns k) * X k ^ l +
          MvPolynomial.C (siteElement g C t.D k ^ l ^ lev g.columns k) * previousValue g a gp X k) ∈
      Algebra.adjoin (RatFunc C)
        (X '' {i : Key g | lev g.columns i < lev g.columns k ∧ g.columns.order (col g.columns i) = 0}) := by
  refine mem_of_values _ _ fun y y' h => ?_
  obtain ⟨x, hx, v1, v2⟩ := conj_value g a gp r f hB inv y k
  obtain ⟨x', hx', v1', v2'⟩ := conj_value g a gp r f hB inv y' k
  have row := scalar_row_witt g a gp f r rep pw k hk x x' fun i hi ho => by
    rw [hx, hx']
    exact h i ⟨hi, ho⟩
  have prev (y : Key g → O C) : eval₂Hom (II155.i C) y (previousValue g a gp X k) = previousValue g a gp y k := by
    unfold previousValue
    split
    · exact eval₂Hom_X' _ _ _
    · exact map_zero _
  have s (P : I → Polynomial ℚ) : siteValue g C P k = II155.i C (siteElement g C P k) := rfl
  simp only [hx, hx', s] at row
  have ev (c : RatFunc C) (y : Key g → O C) : eval₂Hom (II155.i C) y (MvPolynomial.C c) = II155.i C c := eval₂Hom_C _ _ _
  simp only [map_sub, map_add, map_mul, map_pow, ev, eval₂Hom_X', prev]
  rcases hp with rfl | rfl
  · rw [v1, v1']
    linear_combination row.2
  · rw [v2, v2']
    linear_combination row.1

include rep in
/-- **Lemma 3.4, rows of positive order**, as polynomials. For `j > 0` at `k`, the row `k` of the transformed `L`, and of
`Φ`, is `(q^j a)^{ℓ^s} Y_{ν,l,s} + (q^j d_0)^{ℓ^s} Y_{ν,l-1,s}` plus a polynomial in the variables of lower level and in
those of the same level and lower order. -/
theorem positive_row_polynomial (pw : Frame.Powers f) (hB : IsMatrixOf f B) (inv : Inverse (changePoly g a gp B) Q)
    (k : Key g) (hk : 0 < g.columns.order (col g.columns k)) (p : Key g → MvPolynomial (Key g) (RatFunc C))
    (hp : p = r.coords ∨ p = linearCoords g r) :
    conj (changePoly g a gp B) Q p k -
        (MvPolynomial.C (((q : RatFunc C) ^ g.columns.order (col g.columns k) * siteElement g C t.A k) ^
            l ^ lev g.columns k) * X k +
          MvPolynomial.C (((q : RatFunc C) ^ g.columns.order (col g.columns k) * siteElement g C t.D k) ^
            l ^ lev g.columns k) * previousValue g a gp X k) ∈
      Algebra.adjoin (RatFunc C) (X '' {i : Key g | Early g.columns (col g.columns k) (lev g.columns k) i}) := by
  refine mem_of_values _ _ fun y y' h => ?_
  obtain ⟨x, hx, v1, v2⟩ := conj_value g a gp r f hB inv y k
  obtain ⟨x', hx', v1', v2'⟩ := conj_value g a gp r f hB inv y' k
  have row := positive_row_witt g a gp f r rep pw k hk x x' fun i hi => by
    rw [hx, hx']
    exact h i hi
  have prev (y : Key g → O C) : eval₂Hom (II155.i C) y (previousValue g a gp X k) = previousValue g a gp y k := by
    unfold previousValue
    split
    · exact eval₂Hom_X' _ _ _
    · exact map_zero _
  have s (P : I → Polynomial ℚ) : siteValue g C P k = II155.i C (siteElement g C P k) := rfl
  simp only [hx, hx', s] at row
  have ev (c : RatFunc C) (y : Key g → O C) : eval₂Hom (II155.i C) y (MvPolynomial.C c) = II155.i C c := eval₂Hom_C _ _ _
  simp only [map_sub, map_add, map_mul, map_pow, map_natCast, ev, eval₂Hom_X', prev]
  rcases hp with rfl | rfl
  · rw [v1, v1']
    linear_combination row.2
  · rw [v2, v2']
    linear_combination row.1

end Rows

end CandidateII.Local
