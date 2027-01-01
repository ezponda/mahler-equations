import CandidateI.ValuePlaceZeros
import ArticleOne.BAllZeros

/-!
# The vanishing chain of Theorem B at any place, second part (Article I, Corollary 15.4)

Copies of `I6B.auxiliary`, `construct`, `effective`, `all_zeros` and `integer_relation` with the complex
embedding replaced by a field map `φ : K →+* Ω` into a normed field. The count (`Lattice`, `strict_count`,
`band_data`, `contact13B`, the sizes `testHeight` and `ySize`) does not depend on the place and is the stable
one.
-/

set_option autoImplicit false

noncomputable section
namespace CandidateI.ValuePlace
open ArticleI ArticleI.Manuscript I4Base I6B MvPolynomial Elim
open scoped Classical

variable {Ω : Type} [NormedField Ω] {φ : K →+* Ω}

section Auxiliary
variable {I T : Type} [Fintype T] {k d H b e u L d₀ : ℕ} {α : K}

set_option maxHeartbeats 1000000 in
theorem auxiliary (ha : PDisc φ α) (hd : 0 < d₀) (hl : 0 < L)
    {P : MvPolynomial I K} (hp : P ≠ 0) (deg : P.totalDegree ≤ u) (le : u ≤ d)
    (m C : T → ℕ) (hm : ∀ t, 0 < m t)
    (A : T → I → Fin k → K) (li : ∀ t, LinearIndependent K (A t)) (B : T → I → Polynomial K)
    (q : T → K) (nq : ∀ t, q t ≠ 0)
    (a : I → ℕ → K) (v : Fin k → ℕ → K) (x : I → Ω)
    (vx : PValues φ (fun i => PowerSeries.mk (a i)) α x) (rel : P.eval₂ φ x = 0)
    (rep : ∀ t i, Represents (PowerSeries.mk (fun n => liftSeq (m t) (a i) n -
      ∑ j, A t i j * v j n)) (B t i) (I6B.den L))
    (w : Fin e → K) (lw : LinearIndependent ℚ w) (bounds : T → Finset K)
    (bd : ∀ z : Inputs k d H b e u m C, ∀ t s n,
      ((outputs m C w q (fun t => multiple P (A t) (B t) d₀ L u) α z t).coeff s).coeff n ∈ bounds t)
    (size : (∏ t, (bounds t).card^(m t*(d+k).choose k)) <
      b^((H+1)*(d+k).choose k) * ∏ t, (C t)^(e*(m t*(d-u+k).choose k))) :
    ∃ z z' : Box k d H b, encode z - encode z' ≠ 0 ∧
      ∀ t r, r^(m t) = α → ∀ y : Fin k → Ω, PValues φ (fun j => PowerSeries.mk (v j)) r y →
        (fiber r (encode z - encode z')).eval₂ φ y = 0 := by
  let _ : DecidableEq (T → MvPolynomial (Fin k) (Polynomial K)) := Classical.decEq _
  let X := Inputs k d H b e u m C
  let W := fun t => multiple P (A t) (B t) d₀ L u
  let F : X → _ := outputs m C w q W α
  have cmp : (Finset.univ.image F).card < Fintype.card X := by
    rw [input_card u m C hm]
    apply lt_of_le_of_lt _ size
    apply output_card m hm _ bounds
    · rintro _ h t
      obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp h
      exact joint_degree _ _ _ (pol_degree _).1 ((multiple_degree _ _ _ _ _ _).trans deg)
        (pol_degree _).1 le
    · rintro _ h t s
      obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp h
      exact residue_short (hm t) _ _
    rintro _ h
    obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp h
    exact bd z
  have inj : Function.Injective (fun z : X => (encode z.1,fun t => encodeCo w (z.2 t))) := by
    intro z z' h
    apply Prod.ext (encode_inj (congrArg Prod.fst h))
    exact funext fun t => encodeCo_inj w lw (congrFun (congrArg Prod.snd h) t)
  obtain ⟨z,z',ne,zeros⟩ := joint_zeros ha hd hl hp deg m hm A li B q nq a v x vx rel rep
    (fun z : X => encode z.1) (fun z t => encodeCo w (z.2 t)) inj
    (fun z t s => (pol_degree _).2 s |>.trans_lt (Nat.sub_lt (hm t) (by decide))) cmp
  exact ⟨z.1,z'.1,ne,zeros⟩

end Auxiliary

section Construct
variable {I T : Type} [Fintype T] {k d H B a u L d₀ F D R : ℕ} {α : K}

set_option maxHeartbeats 900000 in
theorem construct (ha : PDisc φ α) (Λ : Lattice α) (hc : Λ.cost ≤ 2^a)
    (hd : 0 < d₀) (hl : 0 < L)
    {P : MvPolynomial I K} (hp : P ≠ 0) (deg : P.totalDegree ≤ u)
    (bp : ∀ s, smallInt D (P.coeff s))
    (m : T → ℕ) (hm : ∀ t, 0 < m t)
    (A : T → I → Fin k → K) (li : ∀ t, LinearIndependent K (A t)) (f : T → I → Polynomial K)
    (hR : d₀ ≤ R) (ba : ∀ t i j, smallInt R ((d₀ : K)*A t i j))
    (bf : ∀ t i n, smallInt R ((d₀ : K)*((f t i).coeff n)))
    (df : ∀ t i, (f t i).natDegree ≤ L)
    (seq : I → ℕ → K) (v : Fin k → ℕ → K) (x : I → Ω)
    (vx : PValues φ (fun i => PowerSeries.mk (seq i)) α x) (rel : P.eval₂ φ x = 0)
    (rep : ∀ t i, Represents (PowerSeries.mk (fun n => liftSeq (m t) (seq i) n -
      ∑ j, A t i j * v j n)) (f t i) (I6B.den L))
    (pd : 0 < d) (le : u ≤ d) (wide : 2*F*Λ.e*(a+1)*u*k ≤ d)
    (pay : Fintype.card T < F*B) (small : ∀ t, B ≤ H/m t)
    (fit : ∀ t, u*L+(m t-1) ≤ H)
    (err : ∀ t, 2*F*Λ.e*overhead H (u*L+(m t-1)) (multCost P D k L R u) a*m t ≤ H) :
    ∃ z z' : Box k d H (2^B), encode z - encode z' ≠ 0 ∧
      ∀ t r, r^(m t) = α → ∀ y : Fin k → Ω, PValues φ (fun j => PowerSeries.mk (v j)) r y →
        (fiber r (encode z - encode z')).eval₂ φ y = 0 := by
  let G := fun t => u*L+(m t-1)
  let W := multCost P D k L R u
  let q := fun t => (Λ.b : K)^(H/m t-G t/m t)
  let C := fun t => 2^((a+1)*(H/m t))
  let bounds := fun t => outputBox Λ (m t) (G t) H (2^B*Λ.cost) (W*C t)
  have nq : ∀ t, q t ≠ 0 := fun _ => pow_ne_zero _ (Nat.cast_ne_zero.mpr Λ.pos.ne')
  apply auxiliary ha hd hl hp deg le m C hm A li f q nq seq v x vx rel rep Λ.w Λ.li bounds
  · intro z t s n
    have hu := encode_bound Λ z.1
    have act := multiple_action (L := Λ) P (A t) (f t) d₀ hR bp deg (ba t) (bf t) (df t)
    rw [Fintype.card_fin] at act
    have hv := act (co_bound Λ (z.2 t))
    exact output_mem Λ (hm t) ha.1 (fit t) (encode z.1) (multiple P (A t) (f t) d₀ L u) (encodeCo Λ.w (z.2 t)) hu.1 hv.1 hu.2 hv.2 s n
  apply lt_of_le_of_lt _ (strict_count d k u (a+1) Λ.e F H B m
    (fun t => overhead H (G t) W a) pd le wide err pay)
  apply Finset.prod_le_prod
  intro t _
  exact Nat.pow_le_pow_left (output_cost Λ (fit t) hc (small t)) _

end Construct

section Effective
variable {I T : Type} [Fintype T] {k u L d₀ F D R N : ℕ} {α : K}

theorem effective (ha : PDisc φ α) (Λ : Lattice α) (pf : 0 < F)
    (hd : 0 < d₀) (hl : 0 < L)
    {P : MvPolynomial I K} (hp : P ≠ 0) (deg : P.totalDegree ≤ u)
    (bp : ∀ s, smallInt D (P.coeff s))
    (m : T → ℕ) (hm : ∀ t, 0 < m t) (mn : ∀ t, m t ≤ N)
    (A : T → I → Fin k → K) (li : ∀ t, LinearIndependent K (A t)) (f : T → I → Polynomial K)
    (hR : d₀ ≤ R) (ba : ∀ t i j, smallInt R ((d₀ : K)*A t i j))
    (bf : ∀ t i n, smallInt R ((d₀ : K)*((f t i).coeff n)))
    (df : ∀ t i, (f t i).natDegree ≤ L)
    (seq : I → ℕ → K) (v : Fin k → ℕ → K) (x : I → Ω)
    (vx : PValues φ (fun i => PowerSeries.mk (seq i)) α x) (rel : P.eval₂ φ x = 0)
    (rep : ∀ t i, Represents (PowerSeries.mk (fun n => liftSeq (m t) (seq i) n -
      ∑ j, A t i j * v j n)) (f t i) (I6B.den L)) :
    let B := Fintype.card T / F + 1
    let H := zSize Λ F N B L u (multCost P D k L R u)
    let d := ySize Λ F u k
    ∃ U : ZPoly (Fin k), U ≠ 0 ∧ U.totalDegree ≤ d ∧
      (∀ s, (U.coeff s).natDegree ≤ H) ∧ (∀ s n, smallInt (2^B) ((U.coeff s).coeff n)) ∧
      ∀ t r, r^(m t) = α → ∀ y : Fin k → Ω, PValues φ (fun j => PowerSeries.mk (v j)) r y →
        (fiber r U).eval₂ φ y = 0 := by
  intro B H d
  have pay : Fintype.card T < F*B := by
    unfold B
    exact Nat.lt_mul_div_succ _ pf
  have fit (t : T) := scale_fit (a := bits Λ.cost) (F := F) (e := Λ.e) (B := B)
    (L := L) (u := u) (W := multCost P D k L R u) (hm t) (mn t)
  obtain ⟨z,w,ne,zeros⟩ := construct (d := d) (H := H) ha Λ (bits_le _) hd hl hp deg bp
    m hm A li f hR ba bf df seq v x vx rel rep (by unfold d ySize; omega)
    (by unfold d ySize; omega) (by unfold d ySize; omega) pay
    (fun t => (fit t).1) (fun t => (fit t).2.1) (fun t => (fit t).2.2)
  refine ⟨_,ne,(totalDegree_sub _ _).trans (max_le (pol_degree _).1 (pol_degree _).1),
    ?_,encode_integer z w,zeros⟩
  intro s
  rw [AddMonoidAlgebra.coeff_sub,Finsupp.sub_apply]
  exact (Polynomial.natDegree_sub_le _ _).trans (max_le ((pol_degree _).2 s) ((pol_degree _).2 s))

end Effective

section AllZeros
variable {S : Alphabet} {M b D l C F U : ℕ} {e : S → ℕ} {I : Type} [Fintype I] {α : K}

set_option maxHeartbeats 600000 in
theorem all_zeros (a : I → Weight S M b D) (hs : Bases S) (hm : 0 < M) (hb : 0 < b)
    (norm : Normal S M e) (ind : Independent (fun i => (a i).seq))
    (int : ∀ i, Integral (a i)) (mass : ∀ i, (a i).massBound ≤ C)
    (hl : 0 < l) (t : List S) (p : ∀ i, Periodic (chain D l (a i).seq t))
    (ha : PDisc φ α) (Λ : Lattice α) (pf : 0 < F)
    {P : MvPolynomial I K} (hp : P ≠ 0) (bp : ∀ s, smallInt U (P.coeff s))
    (x : I → Ω) (vx : PValues φ (series a) α x) (rel : P.eval₂ φ x = 0) (N : ℕ) :
    let R := factor D l t*N
    let L := modulus S M R
    let J := (inner S N).card
    ∃ (k : ℕ) (v : Fin k → Weight S L b D) (Q : ZPoly (Fin k)),
      let d := ySize Λ F P.totalDegree k
      let H := testHeight Λ F N J M b D C R L k P U
      k ≤ Fintype.card I * (band S N (factor D l t)).card ∧
      (∀ j, ∃ i, ∃ r ∈ band S N (factor D l t), (v j).seq = liftSeq r (a i).seq) ∧
      Q ≠ 0 ∧ Q.totalDegree ≤ d ∧ (∀ s, (Q.coeff s).natDegree ≤ H) ∧
      (∀ s n, smallInt (2^(J/F+1)) ((Q.coeff s).coeff n)) ∧
      (1 + (testSeries v Q).order ≤
        (↑((H+1)*2^((contactPoly S).eval (k+d+b*(D+1)+Nat.log 2 (2*L)))) : ℕ∞)) ∧
      ∀ m ∈ inner S N, ∀ r : K, r^m = α → ∀ y : Fin k → Ω, PValues φ (series v) r y →
        (fiber r Q).eval₂ φ y = 0 := by
  intro R L J
  obtain ⟨k,v,d₀,card,li,src,hd,bd,h⟩ := band_data a hs hm hb norm ind int mass hl t p N
  choose A f la ba bf df rep using h
  have pos : 0 < L := Nat.mul_pos (dil_pos hs _) hm
  have pm (m : ↥(inner S N)) : 0 < m.val := by
    obtain ⟨w,hw⟩ := (Finset.mem_filter.mp m.property).2
    exact hw ▸ dil_pos hs w
  have mn (m : ↥(inner S N)) : m.val ≤ N :=
    (Finset.mem_range.mp (Finset.mem_filter.mp m.property).1).le
  obtain ⟨Q,ne,deg,z,c,zeros⟩ := effective ha Λ pf hd pos hp le_rfl bp
    (fun m : ↥(inner S N) => m.val) pm mn A la f bd ba bf df (fun i => (a i).seq) (fun j => (v j).seq)
    x vx rel rep
  simp only [Fintype.card_coe] at z c
  have order := contact13B hs pos hb v li Q ne z deg
  rw [Fintype.card_fin] at order
  refine ⟨k,v,Q,card,src,ne,deg,?_,?_,?_,?_⟩
  · exact z
  · exact c
  · exact order
  · exact fun m h => zeros ⟨m,h⟩

end AllZeros

section Relation
variable {I : Type}

theorem integer_relation (φ : K →+* Ω) (x : I → Ω)
    (dep : ¬ @AlgebraicIndependent I K Ω x _ _ φ.toAlgebra) :
    ∃ P : MvPolynomial I ℤ, P ≠ 0 ∧
      (map (Int.castRingHom K) P).eval₂ φ x = 0 := by
  let _ : Algebra K Ω := φ.toAlgebra
  have : CharZero Ω := charZero_of_injective_ringHom φ.injective
  have dep' : ¬ AlgebraicIndependent ℤ x := by
    intro h
    apply dep
    have : Algebra.IsAlgebraic ℤ ℚ := ⟨fun z => (IsFractionRing.isAlgebraic_iff ℤ ℚ ℚ).mpr (Algebra.IsAlgebraic.isAlgebraic z)⟩
    have q : AlgebraicIndependent ℚ x := h.extendScalars _
    exact q.extendScalars _
  rw [algebraicIndependent_iff_injective_aeval,Function.Injective] at dep'
  push Not at dep'
  obtain ⟨P,Q,eq,ne⟩ := dep'
  refine ⟨P-Q,sub_ne_zero.mpr ne,?_⟩
  have E : (eval₂Hom φ x).comp (map (Int.castRingHom K)) =
      (aeval x : MvPolynomial I ℤ →ₐ[ℤ] Ω).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro a; simp
    intro i; simp
  exact (DFunLike.congr_fun E (P-Q)).trans (by simp [eq])

end Relation

/-- The statement of `ValuePlaceDefs`. -/
theorem allZerosAt (Ω : Type) [NormedField Ω] [CompleteSpace Ω] : AllZerosAt Ω := by
  intro S M b D l C F U e I _ α φ a hs hm hb norm ind int mass hl t p ha Λ pf P hp bp x vx rel N
  exact all_zeros a hs hm hb norm ind int mass hl t p ha Λ pf hp bp x vx rel N

/-- The statement of `ValuePlaceDefs`. -/
theorem integerRelationAt (Ω : Type) [NormedField Ω] : IntegerRelationAt Ω := by
  intro I φ x dep
  exact integer_relation φ x dep

end CandidateI.ValuePlace
