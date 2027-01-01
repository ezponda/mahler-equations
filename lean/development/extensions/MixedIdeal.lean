import Mathlib

/-!
# Separated affine observations (II, mixed weights)

The maps on row coefficients need not be injective. For the polynomial
statement the two terminal lists must be algebraically independent *together*.
We lift the two affine systems separately into the quotient by the sum of
the extended ideals, then use one joint polynomial substitution.
-/

set_option autoImplicit false

noncomputable section
namespace BetaII.MixedIdeal

open MvPolynomial

variable {K : Type*} [Field K]

section Rank

variable {A B U V : Type*}
  [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B]
  [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]

/-- A row relation on the disjoint terminal columns splits into two relations. -/
theorem split_kernel (f : A →ₗ[K] U) (g : B →ₗ[K] V) (x : A × B) :
    x ∈ LinearMap.ker (f.prodMap g) ↔
      x.1 ∈ LinearMap.ker f ∧ x.2 ∈ LinearMap.ker g := by
  rw [LinearMap.mem_ker, LinearMap.mem_ker, LinearMap.mem_ker]
  change (f x.1, g x.2) = (0, 0) ↔ _
  simp

/-- Rank of the combined row map, including empty and rank-zero blocks. -/
theorem rank_add [FiniteDimensional K A] [FiniteDimensional K B]
    (f : A →ₗ[K] U) (g : B →ₗ[K] V) :
    Module.finrank K (LinearMap.range (f.prodMap g)) =
      Module.finrank K (LinearMap.range f) + Module.finrank K (LinearMap.range g) := by
  let t : (LinearMap.range f × LinearMap.range g) →ₗ[K] (U × V) :=
    (LinearMap.range f).subtype.prodMap (LinearMap.range g).subtype
  have ht : Function.Injective t := by
    intro x y h
    exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))
  have hr : LinearMap.range (f.prodMap g) = LinearMap.range t := by
    apply SetLike.ext
    intro z
    constructor
    · rintro ⟨⟨a, b⟩, rfl⟩
      exact ⟨(f.rangeRestrict a, g.rangeRestrict b), rfl⟩
    · rintro ⟨⟨⟨u, a, rfl⟩, ⟨v, b, rfl⟩⟩, rfl⟩
      exact ⟨(a, b), rfl⟩
  rw [hr, LinearMap.finrank_range_of_inj ht, Module.finrank_prod]

end Rank

variable {L : Type*} [Field L] [Algebra K L]
variable {I J I' J' : Type*}

/-- Evaluation ideal extended along an inclusion of observation variables. -/
def extended (ι : I → I') (u : I → L) (F : Type*) [Field F] [Algebra F L] :
    Ideal (MvPolynomial I' F) :=
  Ideal.map (rename ι : MvPolynomial I F →ₐ[F] MvPolynomial I' F) (RingHom.ker (aeval (R := F) u))

private theorem extended_le (ι : I → I') (w : I' → L) (u : I → L)
    (h : ∀ i, w (ι i) = u i) :
    extended ι u K ≤ RingHom.ker (aeval (R := K) w) := by
  have he : (aeval (R := K) w).comp (rename ι) = aeval u := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply, rename_X, aeval_X, aeval_X, h]
  apply Ideal.map_le_iff_le_comap.mpr
  intro p hp
  change rename ι p ∈ RingHom.ker (aeval (R := K) w)
  rw [RingHom.mem_ker]
  change ((aeval (R := K) w).comp (rename ι)) p = 0
  rw [he]
  exact RingHom.mem_ker.mp hp

variable [Fintype J] [Fintype J']

/-- Evaluation of one affine block, also used over polynomial and quotient rings. -/
def block {R : Type*} [CommRing R] [Algebra K R]
    (b : I → K) (m : I → J → K) (x : J → R) (i : I) : R :=
  algebraMap K R (b i) + ∑ j, m i j • x j

private theorem map_block {R S : Type*} [CommRing R] [CommRing S]
    [Algebra K R] [Algebra K S] (φ : R →ₐ[K] S)
    (b : I → K) (m : I → J → K) (x : J → R) (i : I) :
    φ (block b m x i) = block b m (fun j => φ (x j)) i := by
  simp only [block, map_add, AlgHom.commutes, map_sum, map_smul]

private def substitution (b : I → K) (m : I → J → K)
    (c : I' → K) (n : I' → J' → K) :
    MvPolynomial (I ⊕ I') K →ₐ[K] MvPolynomial (J ⊕ J') K :=
  aeval (Sum.elim (block b m (fun j => X (Sum.inl j : J ⊕ J')))
    (block c n (fun j => X (Sum.inr j : J ⊕ J'))))

private theorem factor {R : Type*} [CommRing R] [Algebra K R]
    (b : I → K) (m : I → J → K) (c : I' → K) (n : I' → J' → K)
    (a : J → R) (d : J' → R) :
    (aeval (R := K) (Sum.elim a d)).comp (substitution b m c n) =
      aeval (Sum.elim (block b m a) (block c n d)) := by
  apply MvPolynomial.algHom_ext
  intro i
  cases i <;> simp only [AlgHom.comp_apply, substitution, aeval_X, Sum.elim_inl,
    Sum.elim_inr, map_block]

variable [Fintype I] [Fintype I']

/-- Lift the affine equations through any algebra map killing the relations
of the observed list. The auxiliary extension is only linear over K. -/
private theorem lift_block {Q : Type*} [CommRing Q] [Algebra K Q]
    (b : I → K) (m : I → J → K) (x : J → L)
    (q : MvPolynomial I K →ₐ[K] Q)
    (hq : ∀ p, aeval (block b m x) p = 0 → q p = 0) :
    ∃ y : J → Q, ∀ i, block b m y i = q (X i) := by
  let e := aeval (R := K) (block b m x)
  let d : (I → K) →ₗ[K] MvPolynomial I K :=
    (Pi.basisFun K I).constr K (fun i => X i - C (b i))
  let T := e.toLinearMap.comp d
  let g := q.toLinearMap.comp d
  have hk (c : I → K) (hc : T c = 0) : g c = 0 := hq (d c) hc
  obtain ⟨s, hs⟩ := T.rangeRestrict.exists_rightInverse_of_surjective T.range_rangeRestrict
  obtain ⟨f, hf⟩ := (g.comp s).exists_extend
  have hg (c : I → K) : f (T c) = g c := by
    have he : T (s (T.rangeRestrict c)) = T c :=
      congrArg Subtype.val (LinearMap.congr_fun hs (T.rangeRestrict c))
    have hz := hk (s (T.rangeRestrict c) - c) (by rw [map_sub, he, sub_self])
    rw [map_sub, sub_eq_zero] at hz
    exact (LinearMap.congr_fun hf (T.rangeRestrict c)).trans hz
  refine ⟨fun j => f (x j), fun i => ?_⟩
  have hi := hg (Pi.basisFun K I i)
  have hd : d (Pi.basisFun K I i) = X i - C (b i) :=
    Module.Basis.constr_basis _ _ _ _
  change f (e (d (Pi.basisFun K I i))) = q (d (Pi.basisFun K I i)) at hi
  rw [hd, map_sub e, map_sub q, C_eq_algebraMap, q.commutes, e.commutes] at hi
  have hex : e (X i) = block b m x i := aeval_X _ _
  rw [hex] at hi
  change f (block b m x i - algebraMap K L (b i)) = _ at hi
  rw [block, add_sub_cancel_left, map_sum] at hi
  simp only [map_smul] at hi
  unfold block
  rw [hi, add_comm, sub_add_cancel]

/-- No mixed generators are needed after affine transport to jointly
independent terminals. Repeated rows and arbitrary offsets are allowed. -/
theorem ideal_sum (b : I → K) (m : I → J → K) (x : J → L)
    (c : I' → K) (n : I' → J' → K) (y : J' → L)
    (h : AlgebraicIndependent K (Sum.elim x y)) :
    RingHom.ker (aeval (R := K) (Sum.elim (block b m x) (block c n y))) =
      extended (Sum.inl : I → I ⊕ I') (block b m x) K ⊔
      extended (Sum.inr : I' → I ⊕ I') (block c n y) K := by
  let l : I → I ⊕ I' := Sum.inl
  let r : I' → I ⊕ I' := Sum.inr
  let u := block b m x
  let v := block c n y
  let w := Sum.elim u v
  let A := extended l u K ⊔ extended r v K
  let q := Ideal.Quotient.mkₐ K A
  change RingHom.ker (aeval (R := K) w) = A
  apply le_antisymm
  · have hl : extended l u K ≤ A := le_sup_left
    have hr : extended r v K ≤ A := le_sup_right
    obtain ⟨s, hs⟩ := lift_block b m x (q.comp (rename l)) (by
      intro p hp
      change Ideal.Quotient.mk A (rename l p) = 0
      apply Ideal.Quotient.eq_zero_iff_mem.mpr
      exact hl (Ideal.mem_map_of_mem (rename l) (RingHom.mem_ker.mpr hp)))
    obtain ⟨t, ht⟩ := lift_block c n y (q.comp (rename r)) (by
      intro p hp
      change Ideal.Quotient.mk A (rename r p) = 0
      apply Ideal.Quotient.eq_zero_iff_mem.mpr
      exact hr (Ideal.mem_map_of_mem (rename r) (RingHom.mem_ker.mpr hp)))
    let P := substitution b m c n
    have he : (aeval (R := K) (Sum.elim s t)).comp P = q := by
      unfold P
      rw [factor]
      apply MvPolynomial.algHom_ext
      intro i
      cases i with
      | inl i =>
        rw [aeval_X, Sum.elim_inl, hs, AlgHom.comp_apply, rename_X]
      | inr i =>
        rw [aeval_X, Sum.elim_inr, ht, AlgHom.comp_apply, rename_X]
    intro p hp
    have hz : aeval (R := K) (Sum.elim x y) (P p) = 0 := by
      change ((aeval (R := K) (Sum.elim x y)).comp P) p = 0
      unfold P
      rw [factor]
      exact RingHom.mem_ker.mp hp
    have hP : P p = 0 := h (hz.trans (map_zero (aeval (R := K) (Sum.elim x y))).symm)
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change q p = 0
    rw [← he, AlgHom.comp_apply, hP, map_zero]
  · exact sup_le (extended_le l w u (fun _ => rfl)) (extended_le r w v (fun _ => rfl))

end BetaII.MixedIdeal
