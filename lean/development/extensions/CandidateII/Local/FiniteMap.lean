import CandidateII.Local.Triangular
import Mathlib.RingTheory.Noetherian.Basic

/-!
# Finiteness, surjectivity and the fibres of the map of the article (Article II, Lemma 3.4, `norm:diag`, second part)

Printed statement: the maps `L` and `Φ` are finite and surjective on the entire affine space over `k`. For any fixed
scalar input the map on positive orders is a polynomial isomorphism onto the fibre over the resulting scalar output.

`k = C(x)` is `RatFunc C`, `r.coords` are the coordinates of `Φ` as polynomials over `k`, and `linearCoords g r` those of
`L` (`linearCoords_eval`). The hypotheses are `a, b ≠ 0` (`NonzeroWeights C t`) and `gcd(q, ℓ) = 1`.

* `maps_finite`: the ring maps of `Φ` and `L` are finite.
* `maps_surjective`: `Φ` and `L` are surjective on the points over `Ω`, an algebraic closure of `k`.
* `fibre_isomorphism`: with the scalar variables kept as inputs, the map `Y ↦ (πY, Φ(Y)_{j>0})` is a polynomial
  automorphism of the affine space over `k`, with inverse polynomials `Q`; the same for `L`.
* `fibre_points`: for a fixed scalar input `x₀` and every `y` with scalar part `Φ_0(x₀)` there is one and only one `x`
  with scalar part that of `x₀` and `Φ(x) = y`; the same for `L`.

The coordinates are the ones before the change by the Moore matrix. The change is linear and invertible on each level,
does not depend on the scalar or positive order, and so does not affect these statements.

Difference: equivalent form. No external input.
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

section General
variable {F : Type} [Field F] {n : ℕ}

/-- If the variables are polynomials in `m_1, …, m_n`, then `m` is a polynomial automorphism of the affine space. -/
theorem polynomial_inverse (m : Fin n → MvPolynomial (Fin n) F)
    (h : ∀ k, (X k : MvPolynomial (Fin n) F) ∈ Algebra.adjoin F (Set.range m)) :
    ∃ Q : Fin n → MvPolynomial (Fin n) F, (∀ k, aeval m (Q k) = X k) ∧ ∀ k, aeval Q (m k) = X k := by
  rw [Algebra.adjoin_range_eq_range_aeval] at h
  choose Q hQ using h
  let θ : MvPolynomial (Fin n) F →+* MvPolynomial (Fin n) F := (aeval (R := F) m).toRingHom
  have back (p : MvPolynomial (Fin n) F) : θ (aeval Q p) = p := by
    induction p using MvPolynomial.induction_on with
    | C c => simp [θ]
    | add p q hp hq => rw [map_add, map_add, hp, hq]
    | mul_X p k hp =>
      rw [map_mul, map_mul, hp, aeval_X]
      exact congrArg _ (hQ k)
  have it (e : ℕ) : Function.Surjective (θ ^ e) := by
    rw [RingHom.coe_pow]
    exact Function.Surjective.iterate (fun p => ⟨_, back p⟩) e
  have mono : Monotone fun e : ℕ => RingHom.ker (θ ^ e) := monotone_nat_of_le_succ fun e p hp => by
    rw [RingHom.mem_ker] at hp ⊢
    rw [pow_succ', RingHom.mul_def, RingHom.comp_apply, hp, map_zero]
  obtain ⟨e, he⟩ := monotone_stabilizes_iff_noetherian.mpr
    (inferInstance : IsNoetherian (MvPolynomial (Fin n) F) (MvPolynomial (Fin n) F)) ⟨_, mono⟩
  have inj : Function.Injective θ := by
    refine (injective_iff_map_eq_zero θ).mpr fun p hp => ?_
    obtain ⟨z, rfl⟩ := it e p
    have hz : z ∈ RingHom.ker (θ ^ (e + 1)) := by
      rw [RingHom.mem_ker, pow_succ', RingHom.mul_def, RingHom.comp_apply]
      exact hp
    have same : RingHom.ker (θ ^ e) = RingHom.ker (θ ^ (e + 1)) := he (e + 1) (Nat.le_succ e)
    exact RingHom.mem_ker.mp (same.symm ▸ hz)
  refine ⟨Q, hQ, fun k => inj ?_⟩
  rw [back]
  exact (aeval_X m k).symm

theorem eval_aeval {A : Type} [CommRing A] (f : F →+* A) (x : Fin n → A) (m : Fin n → MvPolynomial (Fin n) F)
    (p : MvPolynomial (Fin n) F) :
    eval₂Hom f x (aeval m p) = eval₂Hom f (fun k => eval₂Hom f x (m k)) p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p k hp => simp only [map_mul, hp, aeval_X, eval₂Hom_X']

end General

variable {K L : Type} [Field K] [CharZero K] [NormedField L]
    {l q m M J : ℕ} [hp : Fact l.Prime] [NormedAlgebra ℚ_[l] L]
    {j : K →+* L} {I : Type} {G : I → Type} {N : I → Set (K × K)}
    {t : Data l q I G} {u : Fin m → Index q G N}
    {T : Tags N G} {d : Pair l j T J} {C : Type} [Field C] [Algebra (ZMod l) C]

section Columnwise
omit [CharZero K]

/-- The vector of a column lies in the Witt vectors of a subring that contains the entries of the column. -/
theorem vec_mem {A : Type} [CommRing A] (S : Subring A) (s : Columns l j G) (i : Fin s.count) (x : Fin s.dim → A)
    (h : ∀ k, (s.index k).1 = i → x k ∈ S) : ∃ W : WittVector l S, WittVector.map S.subtype W = vec s x i := by
  refine ⟨WittVector.mk l fun e => if he : e < s.len i then
    ⟨x (s.index.symm ⟨i, ⟨e, he⟩⟩), h _ (by rw [Equiv.apply_symm_apply])⟩ else 0, ?_⟩
  ext e
  rw [WittVector.map_coeff, WittVector.coeff_mk, vec, WittVector.coeff_mk]
  split <;> simp

end Columnwise

variable (g : Grid t j u M J) (a : Model t d) (gp : g.par = a.par)
    (r : LocalRows C g.columns.dim)

/-- The coordinates of `L`, as polynomials over `k`: the Witt difference of `Φ` and `Φ(0)`. -/
def linearCoords (k : Key g) : MvPolynomial (Key g) (RatFunc C) :=
  coords g.columns (fun i => vec g.columns r.coords i -
    vec g.columns (fun b => MvPolynomial.C (constantCoeff (r.coords b))) i) k

omit [CharZero K] [Algebra (ZMod l) C] in
/-- They give the map `L` on the points over `Ω`. -/
theorem linearCoords_eval (w : Setup C q) (y : Key g → O C) (k : Key g) :
    eval₂Hom (II155.i C) y (linearCoords g r k) = linearMap g r w y k := by
  have e1 : (eval₂Hom (II155.i C) y ∘ r.coords) = phi w.world (r.sys 0) (w.world.σ ∘ (w.world.σ.symm ∘ y)) := by
    rw [phiAct, show w.world.σ ∘ (w.world.σ.symm ∘ y) = y from funext fun i => w.world.σ.apply_symm_apply (y i)]
    rfl
  have e2 : (eval₂Hom (II155.i C) y ∘ fun b => MvPolynomial.C (constantCoeff (r.coords b))) =
      phi w.world (r.sys 0) 0 := by
    rw [phiAct]
    funext b
    change eval₂Hom (II155.i C) y (MvPolynomial.C _) = eval₂Hom (II155.i C) 0 (r.coords b)
    rw [eval₂Hom_C, eval₂Hom_zero_apply]
  rw [linearCoords, coords, ← WittVector.map_coeff, map_sub, vecMap, vecMap, e1, e2]
  rfl

omit [CharZero K] [Algebra (ZMod l) C] in
/-- `Φ = L +_W Φ(0)`, as polynomials. -/
theorem coords_eq_plus (k : Key g) : r.coords k =
    plus g.columns (linearCoords g r) (fun b => MvPolynomial.C (constantCoeff (r.coords b))) k := by
  have T := truncCoords g.columns (fun i => vec g.columns r.coords i -
    vec g.columns (fun b => MvPolynomial.C (constantCoeff (r.coords b))) i) (col g.columns k)
  have E : WittVector.truncate (g.columns.len (col g.columns k)) (vec g.columns r.coords (col g.columns k)) =
      WittVector.truncate (g.columns.len (col g.columns k)) (vec g.columns (linearCoords g r) (col g.columns k) +
        vec g.columns (fun b => MvPolynomial.C (constantCoeff (r.coords b))) (col g.columns k)) := by
    rw [map_add]
    change _ = WittVector.truncate _ (vec g.columns (coords g.columns _) _) + _
    rw [T, map_sub, sub_add_cancel]
  have D := congrArg (TruncatedWittVector.coeff (g.columns.index k).2) E
  rw [WittVector.coeff_truncate, WittVector.coeff_truncate] at D
  rw [← vec_at g r.coords k]
  exact D

omit [CharZero K] [Algebra (ZMod l) C] in
/-- A subring that contains the coordinates of `L` in a column contains those of `Φ`. -/
theorem coords_mem (S : Subalgebra (RatFunc C) (MvPolynomial (Key g) (RatFunc C))) (k : Key g)
    (h : ∀ b, col g.columns b = col g.columns k → linearCoords g r b ∈ S) : r.coords k ∈ S := by
  obtain ⟨W, hW⟩ := vec_mem S.toSubring g.columns (col g.columns k) (linearCoords g r) h
  obtain ⟨W', hW'⟩ := vec_mem S.toSubring g.columns (col g.columns k)
    (fun b => MvPolynomial.C (constantCoeff (r.coords b))) fun b _ => S.algebraMap_mem _
  have e : r.coords k = ((W + W').coeff (lev g.columns k) : S.toSubring).val := by
    rw [coords_eq_plus g r k]
    change (vec g.columns (linearCoords g r) (col g.columns k) +
      vec g.columns (fun b => MvPolynomial.C (constantCoeff (r.coords b))) (col g.columns k)).coeff _ = _
    rw [← hW, ← hW', ← map_add, WittVector.map_coeff]
    rfl
  rw [e]
  exact ((W + W').coeff (lev g.columns k)).property

variable (rep : Represents g a gp r) [CharP C l]

include rep in
/-- **Lemma 3.4, finiteness.** `Φ` and `L` are finite maps of the affine space over `k = C(x)`. -/
theorem maps_finite (cop : Nat.Coprime q l) (hab : NonzeroWeights C t) :
    (aeval (R := RatFunc C) r.coords).toRingHom.Finite ∧
      (aeval (R := RatFunc C) (linearCoords g r)).toRingHom.Finite := by
  refine ⟨Joint.Long.II161.systemFinite g a gp r rep cop hab, II161.finite _ fun k => ?_⟩
  have le : out r.coords ≤ out (linearCoords g r) := by
    refine Algebra.adjoin_le ?_
    rintro _ ⟨b, rfl⟩
    exact coords_mem g r _ b fun b' _ => Algebra.subset_adjoin ⟨b', rfl⟩
  obtain ⟨p, hp1, hp2⟩ := Joint.Long.II161.allInt g a gp r rep cop hab k
  refine ⟨p.map (Subalgebra.inclusion le).toRingHom, hp1.map _, ?_⟩
  rw [Polynomial.eval₂_map]
  exact hp2

/-- The scalar variables together with the coordinates of positive order of a map. -/
def fibreMap (p : Key g → MvPolynomial (Key g) (RatFunc C)) (k : Key g) : MvPolynomial (Key g) (RatFunc C) :=
  if g.columns.order (col g.columns k) = 0 then X k else p k

include rep in
theorem fibre_adjoin (cop : Nat.Coprime q l) (hab : NonzeroWeights C t) (k : Key g) :
    (X k : MvPolynomial (Key g) (RatFunc C)) ∈ Algebra.adjoin (RatFunc C) (Set.range (fibreMap g r.coords)) := by
  obtain ⟨W, hW⟩ := weights g.columns
  set S := Algebra.adjoin (RatFunc C) (Set.range (fibreMap g r.coords)) with hS
  have H : ∀ e, ∀ k, W k = e → (X k : MvPolynomial (Key g) (RatFunc C)) ∈ S := by
    intro e
    induction e using Nat.strong_induction_on with
    | _ e ih =>
      intro k hk
      have own : fibreMap g r.coords k ∈ S := Algebra.subset_adjoin ⟨k, rfl⟩
      by_cases h : g.columns.order (col g.columns k) = 0
      · rwa [fibreMap, ite_eq_left h] at own
      rw [fibreMap, ite_eq_right h] at own
      obtain ⟨c, hc, E⟩ := Joint.Long.II162.linear g a gp r rep cop hab k h
      have low : aeval (R := RatFunc C)
          (keep g.columns (g.columns.index k).1 (g.columns.index k).2.val C) (r.coords k) ∈ S := by
        have h1 : aeval (R := RatFunc C) (keep g.columns (g.columns.index k).1 (g.columns.index k).2.val C)
            (r.coords k) ∈ Algebra.adjoin (RatFunc C)
              (Set.range (keep g.columns (g.columns.index k).1 (g.columns.index k).2.val C)) := by
          rw [Algebra.adjoin_range_eq_range_aeval]
          exact ⟨_, rfl⟩
        refine Algebra.adjoin_le ?_ h1
        rintro _ ⟨b, rfl⟩
        unfold keep
        split
        · next hb => exact ih _ (hk ▸ hW k b hb) b rfl
        · exact S.zero_mem
      have e1 : (X k : MvPolynomial (Key g) (RatFunc C)) = MvPolynomial.C c⁻¹ * (r.coords k - aeval (R := RatFunc C)
          (keep g.columns (g.columns.index k).1 (g.columns.index k).2.val C) (r.coords k)) := by
        conv_rhs => lhs; rw [← mul_one (MvPolynomial.C c⁻¹)]
        rw [sub_eq_iff_eq_add.mpr E, mul_one, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hc, map_one, one_mul]
      rw [e1]
      exact S.mul_mem (S.algebraMap_mem _) (S.sub_mem own low)
  exact H _ k rfl

include rep in
/-- **Lemma 3.4, fibres, as polynomial maps.** With the scalar variables kept, the coordinates of positive order of
`Φ` give a polynomial automorphism of the affine space over `k`: the polynomials `Q` give the inverse. The same holds
for `L`. -/
theorem fibre_isomorphism (cop : Nat.Coprime q l) (hab : NonzeroWeights C t) :
    (∃ Q : Key g → MvPolynomial (Key g) (RatFunc C), (∀ k, aeval (fibreMap g r.coords) (Q k) = X k) ∧
        ∀ k, aeval Q (fibreMap g r.coords k) = X k) ∧
      ∃ Q : Key g → MvPolynomial (Key g) (RatFunc C), (∀ k, aeval (fibreMap g (linearCoords g r)) (Q k) = X k) ∧
        ∀ k, aeval Q (fibreMap g (linearCoords g r) k) = X k := by
  refine ⟨polynomial_inverse _ (fibre_adjoin g a gp r rep cop hab), polynomial_inverse _ fun k => ?_⟩
  refine Algebra.adjoin_le ?_ (fibre_adjoin g a gp r rep cop hab k)
  rintro _ ⟨b, rfl⟩
  by_cases h : g.columns.order (col g.columns b) = 0
  · have : fibreMap g r.coords b = fibreMap g (linearCoords g r) b := by
      rw [fibreMap, fibreMap, ite_eq_left h, ite_eq_left h]
    rw [this]
    exact Algebra.subset_adjoin ⟨b, rfl⟩
  · rw [fibreMap, ite_eq_right h]
    refine coords_mem g r _ b fun b' hb => Algebra.subset_adjoin ⟨b', ?_⟩
    rw [fibreMap, ite_eq_right (by rwa [hb])]

variable (w : Setup C q) [CharP (O C) l]

omit [CharZero K] [Algebra (ZMod l) C] [CharP C l] [CharP (O C) l] in
/-- Points of the fibres from the inverse polynomials. -/
theorem points_of_inverse {p : Key g → MvPolynomial (Key g) (RatFunc C)}
    {Q : Key g → MvPolynomial (Key g) (RatFunc C)} (h1 : ∀ k, aeval (fibreMap g p) (Q k) = X k)
    (h2 : ∀ k, aeval Q (fibreMap g p k) = X k) (P : (Key g → O C) → Key g → O C)
    (hP : ∀ x k, eval₂Hom (II155.i C) x (p k) = P x k)
    (supp : ∀ k, g.columns.order (col g.columns k) = 0 → ∀ x y : Key g → O C,
      (∀ i, g.columns.order (col g.columns i) = 0 → x i = y i) → P x k = P y k)
    (x₀ y : Key g → O C) (hy : ∀ k, g.columns.order (col g.columns k) = 0 → y k = P x₀ k) :
    ∃! x : Key g → O C, (∀ k, g.columns.order (col g.columns k) = 0 → x k = x₀ k) ∧ P x = y := by
  have fib (x : Key g → O C) (k : Key g) : eval₂Hom (II155.i C) x (fibreMap g p k) =
      if g.columns.order (col g.columns k) = 0 then x k else P x k := by
    unfold fibreMap
    split
    · exact eval₂Hom_X' _ _ _
    · exact hP x k
  let z : Key g → O C := fun k => if g.columns.order (col g.columns k) = 0 then x₀ k else y k
  let x : Key g → O C := fun k => eval₂Hom (II155.i C) z (Q k)
  have hx (k : Key g) : (if g.columns.order (col g.columns k) = 0 then x k else P x k) = z k := by
    rw [← fib, ← eval₂Hom_X' (II155.i C) z k, ← h2 k, eval_aeval]
  have hs (k : Key g) (hk : g.columns.order (col g.columns k) = 0) : x k = x₀ k := by
    have e := hx k
    rwa [ite_eq_left hk, show z k = x₀ k from ite_eq_left hk] at e
  refine ⟨x, ⟨hs, funext fun k => ?_⟩, ?_⟩
  · by_cases hk : g.columns.order (col g.columns k) = 0
    · rw [supp k hk x x₀ hs, hy k hk]
    · have e := hx k
      rwa [ite_eq_right hk, show z k = y k from ite_eq_right hk] at e
  · rintro x' ⟨h3, h4⟩
    funext k
    have e : (fun b => eval₂Hom (II155.i C) x' (fibreMap g p b)) = z := by
      funext b
      rw [fib]
      by_cases hb : g.columns.order (col g.columns b) = 0
      · rw [ite_eq_left hb, h3 b hb]
        exact (ite_eq_left hb).symm
      · rw [ite_eq_right hb, h4]
        exact (ite_eq_right hb).symm
    rw [← eval₂Hom_X' (II155.i C) x' k, ← h1 k, eval_aeval, e]

omit [CharP (O C) l] in
include rep in
/-- **Lemma 3.4, fibres, on points over `Ω`.** Fix a scalar input `x₀`. For every `y` in the fibre over the resulting
scalar output there is exactly one point with this scalar input whose image is `y`; for `Φ` and for `L`. -/
theorem fibre_points (cop : Nat.Coprime q l) (hab : NonzeroWeights C t) (x₀ y : Key g → O C) :
    ((∀ k, g.columns.order (col g.columns k) = 0 → y k = act (II155.i C) r x₀ k) →
      ∃! x : Key g → O C, (∀ k, g.columns.order (col g.columns k) = 0 → x k = x₀ k) ∧ act (II155.i C) r x = y) ∧
    ((∀ k, g.columns.order (col g.columns k) = 0 → y k = linearMap g r w x₀ k) →
      ∃! x : Key g → O C, (∀ k, g.columns.order (col g.columns k) = 0 → x k = x₀ k) ∧ linearMap g r w x = y) := by
  obtain ⟨⟨Q, h1, h2⟩, Q', h1', h2'⟩ := fibre_isomorphism g a gp r rep cop hab
  have supp (k : Key g) (hk : g.columns.order (col g.columns k) = 0) (x y : Key g → O C)
      (h : ∀ i, g.columns.order (col g.columns i) = 0 → x i = y i) :
      act (II155.i C) r x k = act (II155.i C) r y k :=
    II169.support g a gp r rep w k hk x y fun i => h _ i.property
  refine ⟨points_of_inverse g h1 h2 _ (fun _ _ => rfl) supp x₀ y,
    points_of_inverse g h1' h2' _ (linearCoords_eval g r w) (fun k hk x y h => ?_) x₀ y⟩
  have e := linear_difference g a gp r rep w k x y fun i _ hs => h i (hs hk)
  rw [supp k hk x y h, sub_self] at e
  exact sub_eq_zero.mp e

variable [IsAlgClosed C]

include rep w in
/-- **Lemma 3.4, surjectivity.** `Φ` and `L` are surjective on the points over `Ω`. -/
theorem maps_surjective (cop : Nat.Coprime q l) (hab : NonzeroWeights C t) :
    Function.Surjective (act (II155.i C) r) ∧ Function.Surjective (linearMap g r w) := by
  have onto : Function.Surjective (act (II155.i C) r) := by
    intro y
    let s := g.columns
    let F := act (II155.i C) r
    have H (b : ℕ) : ∃ z : Key g → O C, ∀ k, ht s k < b → F z k = y k := by
      induction b with
      | zero => exact ⟨0, fun k hk => absurd hk (Nat.not_lt_zero _)⟩
      | succ b ih =>
        obtain ⟨z, ok⟩ := ih
        let target (n : ℕ) (i : Fin s.count) :=
          if hn : n < s.len i then
            let k := s.index.symm ⟨i, ⟨n, hn⟩⟩
            y k - F (masked s i n z) k
          else 0
        choose X hX using fun n => Joint.Long.II164.solveOrbit g a gp cop hab n (target n)
        let z' (k : Key g) := if ht s k = b then X (lev s k) (col s k) else z k
        have same (k : Key g) (e : ht s k < b) : z' k = z k := ite_eq_right e.ne
        refine ⟨z', fun k hk => ?_⟩
        have mask : masked s (col s k) (lev s k) z' = masked s (col s k) (lev s k) z :=
          masked_eq _ _ _ _ _ fun i hi =>
            same i ((lower_height s _ _ i hi).trans_le (Nat.lt_succ_iff.mp hk))
        have D := II169.head g a gp r rep k z'
        rw [mask] at D
        by_cases hb : ht s k = b
        · have V (v : V d) : z' (move g a gp k v) = X (lev s k) (shift g a gp (col s k) v) := by
            have e : ht s (move g a gp k v) = b := (ht_move g a gp k v).trans hb
            change (if ht s (move g a gp k v) = b then _ else _) = _
            rw [ite_eq_left e, lev_move, col_move]
          have R := hX (lev s k) (col s k)
          have E : target (lev s k) (col s k) = y k - F (masked s (col s k) (lev s k) z) k := by
            simp only [target]
            rw [dite_eq_left (show lev s k < s.len (col s k) from (s.index k).2.isLt),
              show s.index.symm ⟨col s k, ⟨lev s k, (s.index k).2.isLt⟩⟩ = k from s.index.symm_apply_apply k]
          simp only [V] at D
          rw [R, E] at D
          exact sub_left_inj.mp D
        · have lt : ht s k < b := lt_of_le_of_ne (Nat.lt_succ_iff.mp hk) hb
          have V (v : V d) : z' (move g a gp k v) = z (move g a gp k v) :=
            same _ ((ht_move g a gp k v).trans_lt lt)
          simp only [V] at D
          have D' := II169.head g a gp r rep k z
          rw [← D', sub_left_inj] at D
          exact D.trans (ok k lt)
    obtain ⟨z, hz⟩ := H (s.dim + 1)
    refine ⟨z, funext fun k => hz k (Nat.lt_succ_of_le ?_)⟩
    simpa [ht, height] using (Finset.card_filter_le (univ : Finset (Fin s.dim)) (lower s (s.index k).1 (s.index k).2.val))
  refine ⟨onto, fun y => ?_⟩
  obtain ⟨x, hx⟩ := onto (plus g.columns y (act (II155.i C) r 0))
  refine ⟨x, untranslate g r w y _ ?_⟩
  rw [show w.world.σ ∘ (w.world.σ.symm ∘ x) = x from funext fun i => w.world.σ.apply_symm_apply (x i)]
  exact hx

end CandidateII.Local
