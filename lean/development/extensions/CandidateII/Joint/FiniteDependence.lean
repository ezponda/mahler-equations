import CandidateII.Joint.ScalarDependence
import CandidateII.Joint.FiniteLevels

/-!
# A first scalar dependence on a finite list of sites (Article II, Lemma 5.9, `mixed:reduction`)

Printed statement. "Suppose that the scalar coordinates of `X` are algebraically dependent over `Ω`.
Then there are an additive polynomial `P ≠ 0` over `Ω` in the scalar variables of level zero, with a
nonzero linear term, and `λ ∈ Ω^×`, `μ ∈ Ω` such that `P(X) ∈ Ω` and
`P(LY) = λ (σP)(Y) + μ (σP)(Y)^ℓ`. The same holds for the constant system alone."

Here the constant sites form the finite list of the text: the site `m` has a length `N_m`, zero outside the list,
`N_{dm} ≥ N_m - 1` when `N_m > 1`, and the scalar coordinates are those of Witt level below `N_m`.

* `finite_scalar_dependence`: the lemma for the joint system, `X` a solution in `∏_m W_{N_m}^r`.
* `finite_actual_dependence`: the lemma at the reduced Witt coordinates of the given series, with the sites
  `ρ(m) < N` and the lengths `N - ρ(m)`; `P` uses these sites only. `sites_constant`: these sites are prime to `ℓ`
  and not divisible by `q` when the starting ones are.

The constant system alone is `Cut.const_cut_reduction` and `Cut.const_cut_actual`. The conclusion is
`II168.Relation`: `P = Σ R_i(Y_i)` with additive `R_i`, one of them with `R_i.coeff 1 ≠ 0`.

Difference: the variable blocks are in one grid `g`, so the polynomials `P, Q` of Lemma 3.1, the starting sites and
the length are common to all of them; the text chooses them in each block. The independence statement
`joint_generic_blocks` has a choice for each chain.

The hypothesis on the weights is `a, b ≠ 0` modulo `ℓ` (`Long.NonzeroWeights`), as in the printed proof; none of
(K1)-(K3) is used. No external input.
-/

set_option autoImplicit false

noncomputable section
namespace CandidateII.Joint

open II105 II106 II107 II108 II119 II150 II151 II153 II155 II156 II161 II164 II166 II154 II159 II162 II157
open II168 II169 Finset MvPolynomial CandidateII.Mixed
open CandidateII.Joint.Long (NonzeroWeights)
open CandidateII.Joint.Cut
open scoped Classical

/-- A relation does not depend on the names of the variables. -/
theorem relation_reindex {Ω E J J' : Type} [Field Ω] [Field E] [Fintype J] [Fintype J'] {l : ℕ} {ι : Ω →+* E}
    {σ : Ω ≃+* Ω} (e : J ≃ J') {x : J → E} {x' : J' → E} {f : (J → Ω) → J → Ω} {f' : (J' → Ω) → J' → Ω}
    (hx : ∀ i, x' (e i) = x i) (hf : ∀ (y : J' → Ω) i, f' y (e i) = f (fun k => y (e k)) i)
    (h : II168.Relation l ι σ x f) : II168.Relation l ι σ x' f' := by
  obtain ⟨R, add, ⟨i0, h0⟩, ⟨b, hb⟩, lam, mu, lam0, law⟩ := h
  refine ⟨fun k => R (e.symm k), fun k => add _, ⟨e i0, by simpa only [e.symm_apply_apply] using h0⟩,
    ⟨b, ?_⟩, lam, mu, lam0, fun y => ?_⟩
  · rw [← hb, ← e.sum_comp]
    simp only [hx, e.symm_apply_apply]
  · rw [← e.sum_comp, ← e.sum_comp fun k => ((R (e.symm k)).map σ.toRingHom).eval (y k)]
    simp only [hf, e.symm_apply_apply]
    exact law fun k => y (e k)

/-- The sites `ρ(m) < N` satisfy `ℓ ∤ m` and `q ∤ m` when those of `M0` do: the restriction of the constant sites
to the type `CSite l q` loses none of the sites of the text. -/
theorem sites_constant {l q r' : ℕ} (Es : Fin r' → ConstEq l q) {M0 : Finset ℕ}
    (h0 : ∀ m ∈ M0, m ≠ 0 ∧ ¬ q ∣ m ∧ ¬ l ∣ m) {m Nmax : ℕ} (h : siteRho M0 (allLetters Es) m < Nmax) :
    m ≠ 0 ∧ ¬ q ∣ m ∧ ¬ l ∣ m := by
  obtain ⟨⟨⟨m0, v⟩, hm0, hm⟩, _⟩ := iInf_lt_iff.mp (show siteRho M0 (allLetters Es) m < Nmax from h)
  have hm' : m = m0 * ∏ d ∈ allLetters Es, d ^ v d := hm
  have hl (d : ℕ) (hd : d ∈ allLetters Es) : d ≠ 0 ∧ Nat.Coprime d q ∧ Nat.Coprime d l := by
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hd
    obtain ⟨h1, h2⟩ := (Es i).letters d hi
    exact ⟨by omega, h2.coprime_dvd_right (dvd_mul_right q l), h2.coprime_dvd_right (dvd_mul_left l q)⟩
  have cq : Nat.Coprime (∏ d ∈ allLetters Es, d ^ v d) q :=
    Nat.Coprime.prod_left fun d hd => (hl d hd).2.1.pow_left _
  have cl : Nat.Coprime (∏ d ∈ allLetters Es, d ^ v d) l :=
    Nat.Coprime.prod_left fun d hd => (hl d hd).2.2.pow_left _
  obtain ⟨h1, h2, h3⟩ := h0 m0 hm0
  rw [hm']
  exact ⟨mul_ne_zero h1 (Finset.prod_ne_zero_iff.mpr fun d hd => pow_ne_zero _ (hl d hd).1),
    fun H => h2 (cq.symm.dvd_of_dvd_mul_right H), fun H => h3 (cl.symm.dvd_of_dvd_mul_right H)⟩

variable {K L : Type} [Field K] [CharZero K] [NormedField L]
    {l q m M J : ℕ} [hp : Fact l.Prime] [NormedAlgebra ℚ_[l] L]
    {j : K →+* L} {I : Type} {G : I → Type} {N : I → Set (K × K)}
    {t : Data l q I G} {u : Fin m → Index q G N}
variable {T : Tags N G} {d : Pair l j T J} {𝕜 : Type} [Field 𝕜] [Algebra (ZMod l) 𝕜]
variable (g : Grid t j u M J) (a : Model t d) (gp : g.par = a.par)
    (r : LocalRows 𝕜 g.columns.dim) (rep : Represents g a gp r)
variable [CharP 𝕜 l] {M' : Type} {r' : ℕ} [CharP (O 𝕜) l] [IsAlgClosed 𝕜] {w : Setup 𝕜 q}
  {S : ConstWeights l 𝕜 M' r'} {len : M' → ℕ}
variable (f : II169.Frame d w) (X : M' × Fin r' → WittVector l (E 𝕜)) (ut : M' → WittVector l (O 𝕜))

/-- The scalar coordinates of the truncated joint system: those of the variable rectangle and the constant ones
below the lengths. -/
abbrev TJKey (len : M' → ℕ) (r' : ℕ) := II150.Scalar g.columns ⊕ TKey len r'

/-- A truncated coordinate among all coordinates. -/
def incl (k : TJKey g len r') : II150.Scalar g.columns ⊕ CKey M' r' := Sum.map id Subtype.val k

omit [CharZero K] in
theorem incl_inj : Function.Injective (incl g (len := len) (r' := r')) :=
  Function.Injective.sumMap Function.injective_id Subtype.val_injective

/-- The translated coordinates of the truncated joint system. -/
def TJ (len : M' → ℕ) (x : GW g.columns (O 𝕜) × CG l 𝕜 M' r') (k : TJKey g len r') : E 𝕜 :=
  ZJ g a gp f X x (incl g k)

/-- The rank of a truncated coordinate. -/
def trk (k : TJKey g len r') : ℕ := jrk g (incl g k)

omit [CharP 𝕜 l] [CharP (O 𝕜) l] [IsAlgClosed 𝕜] in
theorem low_cut (k : II150.Scalar g.columns) {R : Set (TJKey g len r')}
    (hR : ∀ i : II150.Scalar g.columns, ht g.columns i.val < ht g.columns k.val → Sum.inl i ∈ R)
    (P : MvPolynomial (Low g k) (O 𝕜)) :
    (fun x : GW g.columns (O 𝕜) × CG l 𝕜 M' r' =>
      eval₂Hom (inc 𝕜) (II169.Z g a gp f x.1 ∘ fun i : Low g k => i.val.val) P) ∈
      polyIn (inc 𝕜) (TJ g a gp f X len) R :=
  eval_mem (inc 𝕜) const_mem_polyIn
    (fun (i : Low g k) (x : GW g.columns (O 𝕜) × CG l 𝕜 M' r') => II169.Z g a gp f x.1 i.val.val)
    (fun i => coord_mem_polyIn (Z := TJ g a gp f X len) (hR i.val i.2)) P

omit [CharP 𝕜 l] [CharP (O 𝕜) l] [IsAlgClosed 𝕜] in
set_option maxHeartbeats 1000000 in
theorem tj_shift0 (k : TJKey g len r') (hk : trk g k = 0) (h : GW g.columns (O 𝕜) × CG l 𝕜 M' r') :
    (fun x => TJ g a gp f X len (x + h) k) ∈ polyIn (inc 𝕜) (TJ g a gp f X len) {i | trk g i = 0} := by
  rcases k with k | k
  · obtain ⟨P, hP⟩ := shiftStep g a gp f k.val k.property _ (low_inj g k) (low_cov g k) h.1
    have H := add_mem (coord_mem_polyIn (ι := inc 𝕜) (Z := TJ g a gp f X len) (k := Sum.inl k)
      (S := {i | trk g i = 0}) hk) (low_cut g a gp f X k (low_zero (M' := M') (r' := r') g k hk) P)
    convert H using 1
    funext x
    exact hP x.1
  · exact polyIn_pull (Z := Tc X len) (Z' := TJ g a gp f X len)
      (f := fun x => Tc X len (x + h.2) k) Prod.snd Sum.inr (fun k hk => hk)
      (fun _ _ => rfl) (cut_shift0 k hk h.2)

omit [CharP 𝕜 l] [IsAlgClosed 𝕜] in
set_option maxHeartbeats 1000000 in
theorem tj_shift (k : TJKey g len r') (hk : 0 < trk g k) (h : GW g.columns (O 𝕜) × CG l 𝕜 M' r') :
    (fun x => TJ g a gp f X len (x + h) k - TJ g a gp f X len x k) ∈
      polyIn (inc 𝕜) (TJ g a gp f X len) {i | trk g i < trk g k} := by
  rcases k with k | k
  · obtain ⟨P, hP⟩ := shiftStep g a gp f k.val k.property _ (low_inj g k) (low_cov g k) h.1
    have H := low_cut g a gp f X (len := len) k (R := {i | trk g i < trk g (len := len) (r' := r') (Sum.inl k)})
      (low_pos (M' := M') (r' := r') g k hk) P
    convert H using 1
    funext x
    exact sub_eq_iff_eq_add'.mpr (hP x.1)
  · exact polyIn_pull (Z := Tc X len) (Z' := TJ g a gp f X len)
      (f := fun x => Tc X len (x + h.2) k - Tc X len x k) Prod.snd Sum.inr (fun k hk => hk)
      (fun _ _ => rfl) (cut_shift k hk h.2)

omit [IsAlgClosed 𝕜] in
set_option maxHeartbeats 1000000 in
theorem tj_motion0 (co : Coherent w.a.pos a) (cl : Closes S len) (sol : Solves w S len ut X)
    (k : TJKey g len r') (hk : trk g k = 0) :
    (fun x => w.a.τ.symm (TJ g a gp f X len (((hom g a gp r rep w).prodMap (Fc w S)) x) k)) ∈
      polyIn (inc 𝕜) (TJ g a gp f X len) {i | trk g i = 0} := by
  rcases k with k | k
  · obtain ⟨P, hP⟩ := motionStep g a gp r rep f k.val k.property _ (low_inj g k) (low_cov g k) co
    have c0 := coord_mem_polyIn (ι := inc 𝕜) (Z := TJ g a gp f X len) (k := Sum.inl k)
      (S := {i | trk g i = 0}) hk
    have H := add_mem (add_mem
      (mul_mem (const_mem_polyIn (w.σ.symm (II169.weight g w t.A k.val))) c0)
      (mul_mem (const_mem_polyIn (w.σ.symm (II169.weight g w t.B k.val))) (pow_mem c0 l)))
      (low_cut g a gp f X k (low_zero (M' := M') (r' := r') g k hk) P)
    convert H using 1
    funext x
    exact hP x.1
  · exact polyIn_pull (Z := Tc X len) (Z' := TJ g a gp f X len)
      (f := fun x => w.a.τ.symm (Tc X len (Fc w S x) k)) Prod.snd Sum.inr (fun k hk => hk)
      (fun _ _ => rfl) (cut_motion0 cl sol k hk)

omit [IsAlgClosed 𝕜] in
set_option maxHeartbeats 1000000 in
theorem tj_motion (test : NonzeroWeights 𝕜 t) (co : Coherent w.a.pos a) (cl : Closes S len)
    (sol : Solves w S len ut X) (k : TJKey g len r') (hk : 0 < trk g k) :
    ∃ a' b' : O 𝕜, b' ≠ 0 ∧
      (fun x => w.a.τ.symm (TJ g a gp f X len (((hom g a gp r rep w).prodMap (Fc w S)) x) k) -
        inc 𝕜 a' * TJ g a gp f X len x k - inc 𝕜 b' * TJ g a gp f X len x k ^ l) ∈
        polyIn (inc 𝕜) (TJ g a gp f X len) {i | trk g i < trk g k} := by
  rcases k with k | k
  · obtain ⟨P, hP⟩ := motionStep g a gp r rep f k.val k.property _ (low_inj g k) (low_cov g k) co
    refine ⟨w.σ.symm (II169.weight g w t.A k.val), w.σ.symm (II169.weight g w t.B k.val),
      (map_ne_zero w.σ.symm).mpr (Long.II169.weight_ne g w test k.val).2, ?_⟩
    have H := low_cut g a gp f X (len := len) k (R := {i | trk g i < trk g (len := len) (r' := r') (Sum.inl k)})
      (low_pos (M' := M') (r' := r') g k hk) P
    convert H using 1
    funext x
    exact motion_alg l (hP x.1)
  · obtain ⟨a', b', hb, H⟩ := cut_motion cl sol k hk
    exact ⟨a', b', hb, polyIn_pull (Z := Tc X len) (Z' := TJ g a gp f X len)
      (f := fun x => w.a.τ.symm (Tc X len (Fc w S x) k) - inc 𝕜 a' * Tc X len x k -
        inc 𝕜 b' * Tc X len x k ^ l) Prod.snd Sum.inr (fun k hk => hk) (fun _ _ => rfl) H⟩

omit [CharP 𝕜 l] [CharP (O 𝕜) l] [IsAlgClosed 𝕜] in
set_option maxHeartbeats 1000000 in
theorem tj_level_zero (Y : M' × Fin r' → PowerSeries 𝕜) (hY : ∀ i, 0 < len i.1 → (X i).coeff 0 = ps 𝕜 (Y i))
    (zero : Function.Injective (eval₂Hom (inc 𝕜)
      (Sum.elim (fun k : {k // level0 g.columns k} => II169.Z g a gp f 0 k.val.val)
        (fun i : {m : M' // 0 < len m} × Fin r' => ps 𝕜 (Y (i.1.val, i.2)))))) :
    Function.Injective (eval₂Hom (inc 𝕜)
      (fun k : {k : TJKey g len r' | trk g k = 0} => TJ g a gp f X len 0 k)) := by
  let e : {k : TJKey g len r' | trk g k = 0} → {k // level0 g.columns k} ⊕ ({m : M' // 0 < len m} × Fin r') :=
    fun k => match k with
      | ⟨Sum.inl k, hk⟩ => Sum.inl ⟨k, (vrk_eq_zero g).mp hk⟩
      | ⟨Sum.inr k, _⟩ => Sum.inr (⟨k.val.1.1, (Nat.zero_le _).trans_lt k.2⟩, k.val.1.2)
  refine inj_of_comp (inc 𝕜) e ?_ _ _ ?_ zero
  · rintro ⟨k | k, hk⟩ ⟨k' | k', hk'⟩ h
    · have h1 := congrArg Subtype.val (Sum.inl.inj h)
      exact Subtype.ext (congrArg Sum.inl h1)
    · exact absurd h Sum.inl_ne_inr
    · exact absurd h Sum.inr_ne_inl
    · have h1 := Sum.inr.inj h
      have h3 : k.val.1 = k'.val.1 := Prod.ext (congrArg (fun z => z.1.val) h1) (congrArg (fun z => z.2) h1)
      have h2 : k.val.2 = k'.val.2 := (grk_eq_zero.mp hk).trans (grk_eq_zero.mp hk').symm
      exact Subtype.ext (congrArg Sum.inr (Subtype.ext (Prod.ext h3 h2)))
  · rintro ⟨k | k, hk⟩
    · rfl
    · have h2 : k.val.2 = 0 := grk_eq_zero.mp hk
      have h3 : Zc X 0 k.val = ps 𝕜 (Y k.val.1) := by
        rw [Zc, Pi.zero_apply, map_zero, add_zero, h2, hY _ ((Nat.zero_le _).trans_lt k.2)]
      exact h3.symm

include rep in
set_option maxHeartbeats 2000000 in
/-- Independence of the scalar coordinates of level zero implies that of all scalar coordinates below the
lengths. -/
theorem tj_frame [Countable M'] (cop : Nat.Coprime q l) (test : NonzeroWeights 𝕜 t) (co : Coherent w.a.pos a)
    (cl : Closes S len) (sol : Solves w S len ut X)
    (Y : M' × Fin r' → PowerSeries 𝕜) (hY : ∀ i, 0 < len i.1 → (X i).coeff 0 = ps 𝕜 (Y i))
    (zero : Function.Injective (eval₂Hom (inc 𝕜)
      (Sum.elim (fun k : {k // level0 g.columns k} => II169.Z g a gp f 0 k.val.val)
        (fun i : {m : M' // 0 < len m} × Fin r' => ps 𝕜 (Y (i.1.val, i.2)))))) :
    Function.Injective (eval₂Hom (inc 𝕜) (TJ g a gp f X len 0)) :=
  graded_generic (inc 𝕜) w.σ w.a.τ (fun z => (w.comm z).symm) (TJ g a gp f X len)
    ((hom g a gp r rep w).prodMap (Fc w S)) (trk g) (tj_shift0 g a gp f X)
    (tj_motion0 g a gp r rep f X ut co cl sol) (tj_shift g a gp f X)
    (tj_motion g a gp r rep f X ut test co cl sol) (sumPi (planeProj g a gp) cproj)
    (sum_dense (plane_dense g a gp r rep w cop test) (const_dense w S))
    (fun k hk => by
      have h : Band (inc 𝕜) w.σ l ((hom g a gp r rep w).prodMap (Fc w S)) (sumPi (planeProj g a gp) cproj)
          (ZJ g a gp f X) (jrk g) (incl g k) := by
        rcases k with k | k
        · exact band_left (F' := Fc w S) (π' := cproj) (Z' := Zc X) (rk' := grk)
            (scalar_band g a gp r rep f cop test k hk)
        · have h0 : Band (inc 𝕜) w.σ l (Fc w S) cproj (Zc X) grk k.val := const_band w S X k.val hk
          exact band_right (F := hom g a gp r rep w) (π := planeProj g a gp)
            (Z := fun x (k : II150.Scalar g.columns) => II169.Z g a gp f x k.val) (rk := vrk g) h0
      exact band_comp (incl g) (incl_inj g) h)
    (fun H hH => total_comp (incl g) (incl_inj g) (scalar_total g a gp f X H hH))
    (tj_level_zero g a gp f X Y hY zero)

include rep in
set_option maxHeartbeats 2000000 in
/-- **Article II, Lemma 5.9 (`mixed:reduction`) for the joint system, on a finite list of constant sites with
lengths.** `g` is a completed rectangle of the variable blocks. The constant site `i` is `m' i` and has the
length `len i`, zero outside the list; `Closes` is `N_{dm} ≥ N_m - 1` when `N_m > 1`, and `X` solves the constant
system in `∏_m W_{N_m}^r`. If the scalar coordinates of the joint tuple, those of the constant sites below the
lengths, are algebraically dependent over `Ω`, there is a relation `P(X) ∈ Ω` among those of level zero, `P`
additive over `Ω` with a nonzero linear term, and `P(LY) = λ (σP)(Y) + μ (σP)(Y)^ℓ` with `λ ≠ 0`; `P` uses only
constant sites of the list. The condition on the variable weights is `a, b ≠ 0`. -/
theorem finite_scalar_dependence [Countable M'] (cop : Nat.Coprime q l) (test : NonzeroWeights 𝕜 t)
    (co : Coherent w.a.pos a) (m' : M' → ℕ) (hu : ∀ i, (ut i).coeff 0 = thetaO w (m' i))
    (cl : Closes S len) (sol : Solves w S len ut X)
    (Y : M' × Fin r' → PowerSeries 𝕜) (hY : ∀ i, 0 < len i.1 → (X i).coeff 0 = ps 𝕜 (Y i))
    (dep : ¬ Function.Injective (eval₂Hom (inc 𝕜)
      (Sum.elim (fun k : II150.Scalar g.columns => point g.columns w.world k.val)
        (fun k : TKey len r' => (X k.val.1).coeff k.val.2)))) :
    ∃ s : Finset M', (∀ m ∈ s, 0 < len m) ∧
      II168.Relation l (inc 𝕜) w.σ (jointZero g a gp w Y s) (jointOp g w S s) := by
  by_contra no
  push Not at no
  apply dep
  obtain ⟨f⟩ := frame w d
  let B : Set M' := {m | 0 < len m}
  have sol0 := cut_level_zero sol m' hu Y hY
  have h0 : Function.Injective (eval₂Hom (inc 𝕜) (Sum.elim (baseX g a gp w)
      fun i : B × Fin r' => ps 𝕜 (Y (i.1.val, i.2)))) :=
    inj_of_finite_sites _ _ _ fun s => by
      by_contra h
      have rel := joint_zero_dependence g a gp r rep w (restrictWeights S B) test co (fun i : B => m' i.val)
        (fun i : B × Fin r' => Y (i.1.val, i.2))
        (fun i => cut_level_zero_on (fun i : B => i.val) m' Y sol0 i i.1.2) s h
      refine no (s.map (Function.Embedding.subtype _)) (fun m hm => ?_) ?_
      · obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hm
        exact i.2
      · let e0 : s ≃ s.map (Function.Embedding.subtype (· ∈ B)) :=
          Equiv.ofBijective (fun i => ⟨i.val.val, Finset.mem_map_of_mem _ i.2⟩)
            ⟨fun i k hik => by
              have h1 : i.val.val = k.val.val :=
                congrArg (fun z : s.map (Function.Embedding.subtype (· ∈ B)) => z.val) hik
              exact Subtype.ext (Subtype.ext h1), fun ⟨m, hm⟩ => by
              obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hm
              exact ⟨⟨i, hi⟩, rfl⟩⟩
        refine relation_reindex (Equiv.sumCongr (Equiv.refl _) (e0.prodCongr (Equiv.refl _))) ?_ ?_ rel
        · rintro (k | k) <;> rfl
        · rintro y (k | k)
          · rfl
          · have c := cpar_site (fun i : s => e0 i) (fun i => y (Sum.inr i)) k
            have c' : (cpar (e0 k.1, k.2)).elim 0 (y ∘ Sum.inr) =
                (cpar k).elim 0 (fun i : s × Fin r' => y (Sum.inr (e0 i.1, i.2))) := c.symm
            have L1 : jointOp g w S (s.map (Function.Embedding.subtype (· ∈ B))) y (Sum.inr (e0 k.1, k.2)) =
                constOp w S (s.map (Function.Embedding.subtype (· ∈ B))) (y ∘ Sum.inr) (e0 k.1, k.2) := rfl
            have L2 : constOp w S (s.map (Function.Embedding.subtype (· ∈ B))) (y ∘ Sum.inr) (e0 k.1, k.2) =
                constOp w (restrictWeights S B) s (fun i => y (Sum.inr (e0 i.1, i.2))) k := by
              simp only [constOp, CandidateII.Mixed.rows, c']
              rfl
            exact L1.trans L2
  have h1 := tj_frame g a gp r rep f X ut cop test co cl sol Y hY
    (joint_layer_frame g a gp w f _ (raw_of_plane g a gp _ h0))
  have e : TJ g a gp f X len 0 = Sum.elim (fun k : II150.Scalar g.columns => II169.Z g a gp f 0 k.val)
      (fun k : TKey len r' => (X k.val.1).coeff k.val.2) := by
    funext k
    rcases k with k | k
    · rfl
    · change Zc X 0 k.val = _
      rw [Zc, Pi.zero_apply, map_zero, add_zero]
      rfl
  rw [e] at h1
  exact joint_finish g a gp w f _ h1

variable (w)

include rep in
/-- **Article II, Lemma 5.9 at the actual tuple, with the finite list of sites of the text.** `Es` is any list of
constant equations, `M0` the set of starting sites and `N` the common bound; the constant sites are those with
`ρ(m) < N`, a finite list (`Cut.sites_finite`), the site `m` has the length `N - ρ(m)`, and the constant
coordinates are the reduced Witt coordinates of the divided differences `W_{[i]}(x^m)` below these lengths.
`P` uses only sites of this list. In the text `M0` is the set of the parts prime to `ℓ` of the labels, and
`N = 1 + max s` for the labels `m ℓ^s`; here both are arbitrary.

Difference: one grid, hence one choice of `P, Q`, starting sites and length, for all the variable blocks. -/
theorem finite_actual_dependence (cop : Nat.Coprime q l) (test : NonzeroWeights 𝕜 t)
    (co : Coherent w.a.pos a) (hq : 2 ≤ q) (Es : Fin r' → ConstEq l q) (M0 : Finset ℕ) (Nmax : ℕ)
    (dep : ¬ Function.Injective (eval₂Hom (inc 𝕜)
      (Sum.elim (fun k : II150.Scalar g.columns => point g.columns w.world k.val)
        (fun k : TKey (actualLen Es M0 Nmax) r' => (constTuple j hq Es w k.val.1).coeff k.val.2)))) :
    ∃ s : Finset (CSite l q), (∀ m ∈ s, siteRho M0 (allLetters Es) m.val < Nmax) ∧
      II168.Relation l (inc 𝕜) w.σ
        (jointZero g a gp w (fun k => PowerSeries.map (resC j 𝕜)
          (PowerSeries.expand k.1.val k.1.2.1 (Ser j hq Es k.2))) s)
        (jointOp g w (actualWeights j Es 𝕜) s) := by
  obtain ⟨s, hs, rel⟩ := finite_scalar_dependence g a gp r rep (constTuple j hq Es w) (thetaW w) cop test co
    (fun m : CSite l q => m.val) (thetaW_zero w) (actual_closes j Es M0 Nmax)
    (fun i k _ => congrArg (fun z => z.coeff k) (constTuple_eq j hq Es w i))
    (fun k => PowerSeries.map (resC j 𝕜) (PowerSeries.expand k.1.val k.1.2.1 (Ser j hq Es k.2)))
    (fun _ _ => wittRed_zero j w _) dep
  exact ⟨s, fun m hm => siteLen_pos.mp (hs m hm), rel⟩

end CandidateII.Joint
