import CandidateI.ValuePlaceDefs
/-!
# The vanishing chain of Theorem B at any place, first part (Article I, Corollary 15.4)

Copies of `I6B.root_disc`, `q_nonzero`, `affine_fibers`, `multiple_inj`, `multiple_zero`, `collision`,
`lift_sum`, `band_values` and `joint_zeros` with the complex embedding replaced by a field map
`φ : K →+* Ω` into a normed field and the condition `|α| < 1` by `‖φ α‖ < 1`. The algebraic statements of the
chain (`root_test`, `product_injective`, `fiber_multiple`, `joint_eq`) do not involve the place and are
the stable ones.

`regularSum_place` replaces `ArticleI.regularSum`. In `ℂ` a convergent series converges absolutely; here
the value of a rational series is found by multiplying with its denominator, a polynomial, which needs
convergence only.
-/

set_option autoImplicit false

noncomputable section
namespace CandidateI.ValuePlace
open ArticleI ArticleI.Manuscript I4Base I6B MvPolynomial
open I4Descenso.Specialization renaming term → pterm
open scoped Classical

variable {Ω : Type} [NormedField Ω] {φ : K →+* Ω}

/-! ### Values of rational series -/

/-- The value of `D f` for a polynomial `D`. -/
theorem polynomial_mul (D : Polynomial K) {f : Series} {r : K} {y : Ω}
    (h : HasSum (pterm φ f (φ r)) y) :
    HasSum (pterm φ ((D : Series) * f) (φ r)) (φ (D.eval r) * y) := by
  induction D using Polynomial.induction_on with
  | C a =>
    convert h.mul_left (φ a) using 1
    · funext n
      simp [pterm, Polynomial.coe_C, PowerSeries.coeff_C_mul, mul_assoc]
    · simp
  | add P Q p q =>
    convert p.add q using 1
    · funext n
      simp [pterm, Polynomial.coe_add, add_mul]
    · simp [add_mul]
  | monomial n a p =>
    have s : ((Polynomial.C a * Polynomial.X ^ (n + 1) : Polynomial K) : Series) * f =
        PowerSeries.X * (((Polynomial.C a * Polynomial.X ^ n : Polynomial K) : Series) * f) := by
      simp only [Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_X]
      ring
    rw [s]
    refine (hasSum_nat_add_iff' 1).mp ?_
    convert p.mul_left (φ r) using 1
    · funext k
      simp only [pterm, PowerSeries.coeff_succ_X_mul]
      ring
    · simp [pterm]
      ring

/-- The sum of a rational series regular at `r` is its value. -/
theorem regularSum_place {f : Series} {r k : K} {y : Ω} (h : RegularValue f r k)
    (s : HasSum (pterm φ f (φ r)) y) : y = φ k := by
  obtain ⟨N, D, ⟨_, rep⟩, hd, e⟩ := h
  have a := polynomial_mul (φ := φ) D s
  rw [rep] at a
  have b := I4Descenso.Specialization.polynomialSum φ N r
  have eq := a.unique b
  rw [e, map_mul, mul_comm (φ k)] at eq
  exact mul_left_cancel₀ ((map_ne_zero φ).mpr hd) eq

/-! ### Roots of `α` and the fibres -/

section Fibres
variable {I J : Type} [Fintype J] {m d L u : ℕ} {α : K}

theorem root_disc (hm : 0 < m) (ha : PDisc φ α) {r : K} (h : r^m = α) :
    PDisc φ r := by
  constructor
  · intro z
    apply ha.1
    rw [← h,z,zero_pow hm.ne']
  by_contra! bad
  have H := ha.2
  rw [← h,map_pow,norm_pow] at H
  exact H.not_ge (one_le_pow₀ bad)

theorem q_nonzero (ha : PDisc φ α) {L : ℕ} (p : 0 < L) :
    (1 : K) - α^L ≠ 0 := by
  intro z
  have h := congrArg (fun x => ‖φ x‖) (sub_eq_zero.mp z)
  simp only [map_one,norm_one,map_pow,norm_pow] at h
  exact (pow_lt_one₀ (norm_nonneg _) ha.2 p.ne').ne h.symm

theorem affine_fibers (hm : 0 < m) (ha : PDisc φ α) (W V : MvPolynomial J (Polynomial K))
    (A : I → J → K) (li : LinearIndependent K A) (b : K → I → K)
    {P : MvPolynomial I K} (hp : P ≠ 0) (u : ℕ) {d L : ℕ} (hd : 0 < d) (hl : 0 < L)
    (spec : ∀ r : K, r^m = α →
      fiber r W = C (((d : K)*(1-r^L))^u) * bind₁ (I6B.affine A (b r)) P)
    (short : ∀ s, (V.coeff s).natDegree < m)
    (z : ∀ r : K, r^m = α → fiber r (W*V) = 0) : V = 0 := by
  refine product_injective hm ha.1 W V ?_ short z
  intro r hr
  rw [spec r hr]
  exact affine_nonzero A _ li hp (mul_ne_zero (Nat.cast_ne_zero.mpr hd.ne')
    (q_nonzero (root_disc hm ha hr) hl)) u

theorem multiple_inj (hm : 0 < m) (ha : PDisc φ α) (hd : 0 < d) (hl : 0 < L)
    {P : MvPolynomial I K} (hp : P ≠ 0) (deg : P.totalDegree ≤ u)
    {A : I → J → K} (li : LinearIndependent K A) (B : I → Polynomial K)
    (V : MvPolynomial J (Polynomial K)) (short : ∀ s, (V.coeff s).natDegree < m)
    (z : ∀ r : K, r^m = α → fiber r (multiple P A B d L u * V) = 0) : V = 0 := by
  refine affine_fibers hm ha _ _ A li (fun r k => (B k).eval r / (1-r^L))
    hp u hd hl ?_ short z
  intro r hr
  exact fiber_multiple P A B d deg r (q_nonzero (root_disc hm ha hr) hl)

theorem multiple_zero (hm : 0 < m) (ha : PDisc φ α) (hl : 0 < L)
    {P : MvPolynomial I K} (deg : P.totalDegree ≤ u) (A : I → J → K) (B : I → Polynomial K)
    (r : K) (hr : r^m = α) (y : J → Ω) (x : I → Ω)
    (eq : ∀ i, x i = φ ((B i).eval r / (1-r^L)) + ∑ j, φ (A i j)*y j)
    (rel : P.eval₂ φ x = 0) :
    (fiber r (multiple P A B d L u)).eval₂ φ y = 0 := by
  rw [fiber_multiple P A B d deg r (q_nonzero (root_disc hm ha hr) hl)]
  let f := I6B.affine A (fun k => (B k).eval r / (1-r^L))
  have E : (eval₂Hom φ y).comp (bind₁ f).toRingHom = eval₂Hom φ x := by
    apply MvPolynomial.ringHom_ext
    · intro a; simp
    intro i
    simp [f,I6B.affine,eq]
  change eval₂Hom φ y (_ * bind₁ f P) = 0
  rw [map_mul,show eval₂Hom φ y (bind₁ f P) = 0 from
    (DFunLike.congr_fun E P).trans rel,mul_zero]

end Fibres

section Collision
variable {I J T : Type} [Fintype J] {d L u : ℕ} {α : K}

theorem collision (ha : PDisc φ α) (hd : 0 < d) (hl : 0 < L)
    {P : MvPolynomial I K} (hp : P ≠ 0) (deg : P.totalDegree ≤ u)
    (m : T → ℕ) (hm : ∀ t, 0 < m t)
    (A : T → I → J → K) (li : ∀ t, LinearIndependent K (A t)) (B : T → I → Polynomial K)
    (q : T → K) (nq : ∀ t, q t ≠ 0)
    {X Y : Type} [Fintype X] [Fintype Y] (size : Fintype.card Y < Fintype.card X)
    (U : X → MvPolynomial J (Polynomial K)) (V : X → T → MvPolynomial J (Polynomial K))
    (inj : Function.Injective fun a => (U a,V a))
    (short : ∀ a t s, ((V a t).coeff s).natDegree < m t)
    (out : X → Y) (same : ∀ a b, out a = out b → ∀ t r, r^(m t) = α →
      C (q t) * fiber r (U a - U b) =
        fiber r (multiple P (A t) (B t) d L u * (V a t - V b t))) :
    ∃ a b, U a - U b ≠ 0 ∧ ∀ t r, r^(m t) = α → ∀ y : J → Ω, ∀ x : I → Ω,
      (∀ i, x i = φ ((B t i).eval r / (1-r^L)) + ∑ j, φ (A t i j)*y j) →
      P.eval₂ φ x = 0 → (fiber r (U a - U b)).eval₂ φ y = 0 := by
  obtain ⟨a,b,ne,h⟩ := Fintype.exists_ne_map_eq_of_card_lt out size
  refine ⟨a,b,?_,?_⟩
  · intro z
    apply ne
    apply inj
    apply Prod.ext (sub_eq_zero.mp z)
    change V a = V b
    funext t
    apply sub_eq_zero.mp
    apply multiple_inj (hm t) ha hd hl hp deg (li t) (B t)
    · intro s
      rw [AddMonoidAlgebra.coeff_sub,Finsupp.sub_apply]
      exact (Polynomial.natDegree_sub_le _ _).trans_lt (max_lt (short a t s) (short b t s))
    intro r hr
    rw [← same a b h t r hr,z,map_zero,mul_zero]
  intro t r hr y x eq rel
  have E := congrArg (eval₂Hom φ y) (same a b h t r hr)
  have Z := multiple_zero (d := d) (hm t) ha hl deg (A t) (B t) r hr y x eq rel
  change eval₂Hom φ y _ = 0 at Z
  rw [map_mul,eval₂Hom_C,map_mul (fiber r),map_mul,Z,zero_mul] at E
  exact (mul_eq_zero.mp E).resolve_left ((map_ne_zero_iff φ φ.injective).mpr (nq t))

end Collision

/-! ### Values on the bands -/

section Bands
variable {I J : Type} [Fintype J] {m L : ℕ} {α r : K}

theorem lift_sum (hm : 0 < m) (hr : r^m = α) (a : ℕ → K) (x : Ω)
    (h : HasSum (pterm φ (PowerSeries.mk a) (φ α)) x) :
    HasSum (pterm φ (PowerSeries.mk (liftSeq m a)) (φ r)) x := by
  have inj : Function.Injective (fun n : ℕ => m*n) := fun _ _ e =>
    Nat.eq_of_mul_eq_mul_left hm e
  apply (inj.hasSum_iff ?_).mp
  · apply h.congr
    intro n
    simp [Function.comp,pterm,liftSeq,Nat.mul_div_cancel_left _ hm,← hr,pow_mul]
  intro n hn
  have nd : ¬ m ∣ n := fun ⟨k,e⟩ => hn ⟨k,e.symm⟩
  simp [pterm,liftSeq,nd]

theorem band_values (hm : 0 < m) (ha : PDisc φ α) (hl : 0 < L)
    (hr : r^m = α) (a : I → ℕ → K) (v : J → ℕ → K)
    (x : I → Ω) (y : J → Ω)
    (vx : PValues φ (fun i => PowerSeries.mk (a i)) α x)
    (vy : PValues φ (fun j => PowerSeries.mk (v j)) r y)
    (A : I → J → K) (B : I → Polynomial K)
    (rep : ∀ i, Represents (PowerSeries.mk (fun n => liftSeq m (a i) n -
      ∑ j, A i j * v j n)) (B i) (I6B.den L)) (i : I) :
    x i = φ ((B i).eval r / (1-r^L)) + ∑ j, φ (A i j)*y j := by
  have nz := q_nonzero (root_disc hm ha hr) hl
  have rv : RegularValue _ r ((B i).eval r / (1-r^L)) :=
    ⟨_,_,rep i,by simpa [I6B.den] using nz,by simp [I6B.den,div_mul_cancel₀ _ nz]⟩
  apply sub_eq_iff_eq_add.mp
  apply regularSum_place rv
  apply ((lift_sum hm hr (a i) (x i) (vx i)).sub (I4Descenso.Specialization.linearSum φ vy (A i))).congr
  intro n
  simp [pterm,PowerSeries.smul_eq_C_mul,PowerSeries.coeff_C_mul,sub_mul,Finset.sum_mul]

end Bands

section Joint
variable {I J T : Type} [Fintype J] {d L u : ℕ} {α : K}

theorem joint_zeros (ha : PDisc φ α) (hd : 0 < d) (hl : 0 < L)
    {P : MvPolynomial I K} (hp : P ≠ 0) (deg : P.totalDegree ≤ u)
    (m : T → ℕ) (hm : ∀ t, 0 < m t)
    (A : T → I → J → K) (li : ∀ t, LinearIndependent K (A t)) (B : T → I → Polynomial K)
    (q : T → K) (nq : ∀ t, q t ≠ 0)
    (a : I → ℕ → K) (v : J → ℕ → K) (x : I → Ω)
    (vx : PValues φ (fun i => PowerSeries.mk (a i)) α x) (rel : P.eval₂ φ x = 0)
    (rep : ∀ t i, Represents (PowerSeries.mk (fun n => liftSeq (m t) (a i) n -
      ∑ j, A t i j * v j n)) (B t i) (I6B.den L))
    {X : Type} [Fintype X] (U : X → MvPolynomial J (Polynomial K))
    (V : X → T → MvPolynomial J (Polynomial K))
    (inj : Function.Injective fun z => (U z,V z))
    (short : ∀ z t s, ((V z t).coeff s).natDegree < m t)
    (size : (Finset.univ.image (fun z t =>
      joint (m t) α (q t) (U z) (multiple P (A t) (B t) d L u) (V z t))).card < Fintype.card X) :
    ∃ z w, U z - U w ≠ 0 ∧ ∀ t r, r^(m t) = α → ∀ y : J → Ω,
      PValues φ (fun j => PowerSeries.mk (v j)) r y →
      (fiber r (U z - U w)).eval₂ φ y = 0 := by
  let f := fun z t => joint (m t) α (q t) (U z) (multiple P (A t) (B t) d L u) (V z t)
  let Y := Finset.univ.image f
  let out : X → ↥Y := fun z => ⟨f z,Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  have lt : Fintype.card ↥Y < Fintype.card X := by rwa [Fintype.card_coe]
  obtain ⟨z,w,ne,h⟩ := collision ha hd hl hp deg m hm A li B q nq lt U V inj short out
    (fun z w e t r hr => joint_eq hr _ _ _ _ _ _ (congrFun (congrArg Subtype.val e) t))
  exact ⟨z,w,ne,fun t r hr y vy =>
    h t r hr y x (band_values (hm t) ha hl hr a v x y vx vy (A t) (B t) (rep t)) rel⟩

end Joint

end CandidateI.ValuePlace
