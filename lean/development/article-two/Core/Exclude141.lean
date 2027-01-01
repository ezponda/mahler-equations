import Core.Read140
namespace II141
open Polynomial II131 II140
variable {K : Type} [Field K]
theorem ratio (σ : K ≃+* K) {a b l u v : K} {i j : ℕ}
    (hb : b ≠ 0) (hu : u ≠ 0) (hv : v ≠ 0)
    (e : u*a^i = l*σ u) (f : v*b^j = l*σ v) :
    σ (u/v) / (u/v) = a^i/b^j := by
  rw [map_div₀]
  have hσ : σ v ≠ 0 := (map_ne_zero_iff σ σ.injective).mpr hv
  field_simp
  linear_combination σ u * f - σ v * e
variable [Infinite K] [IsAlgClosed K] {p : ℕ} [hp : Fact p.Prime] [CharP K p]
theorem exclude (P Q : K[X]) (σ : K ≃+* K) (a b d l m : K)
    (ha : a ≠ 0)
    (k1 : ∀ f : K, f ≠ 0 → ∀ i j : ℕ, σ f/f = a^i/a^j → i = j)
    (k2 : ¬∃ u v : K, σ u-u = d/a ∧ σ v - a^(p-1)*v = (b/a)*(u-(σ u)^p))
    (ap : AdditiveEval P) (aq : AdditiveEval Q)
    (e : P.comp (block p a b) = (block p l m).comp (P.map σ.toRingHom))
    (f : Q.comp (block p a b) + P.comp (C d * X) = (block p l m).comp (Q.map σ.toRingHom)) :
    P = 0 := by
  classical
  by_contra pn
  let z := P.support.min' (support_nonempty.mpr pn)
  have hz : z ∈ P.support := Finset.min'_mem _ _
  obtain ⟨n,hn⟩ := II129.powers p P ap hz
  have nz := mem_support_iff.mp hz
  have low (j : ℕ) (hj : j < z) : P.coeff j = 0 := by
    by_contra h
    exact (not_le_of_gt hj) (Finset.min'_le _ _ (mem_support_iff.mpr h))
  have pos : 0 < z := hn.symm ▸ pow_pos hp.out.pos n
  have E : P.comp (block p a b) + (0 : K[X]).comp (C d * X) = (block p l m).comp (P.map σ.toRingHom) := by simpa using e
  have A := II140.first P 0 σ a b d l m ap E z pos low
  simp only [coeff_zero,zero_mul,add_zero] at A
  have qlow (i : ℕ) (hi : i < z) : Q.coeff i = 0 := by
    induction i using Nat.strong_induction_on with
    | h i ih =>
      by_contra ne
      obtain ⟨j,hj⟩ := II129.powers p Q aq (mem_support_iff.mpr ne)
      have B := II140.first Q P σ a b d l m aq f i (hj.symm ▸ pow_pos hp.out.pos j)
        (fun k hk => ih k hk (hk.trans hi))
      rw [low i hi,zero_mul,add_zero] at B
      exact hi.ne (k1 _ (div_ne_zero ne nz) i z (ratio σ ha ne nz B A))
  have B := II140.first Q P σ a b d l m aq f z pos qlow
  rw [hn] at nz A B
  have A' := II140.nextCoeff P 0 σ a b d l m ap E n
  simp only [coeff_zero,zero_mul,add_zero] at A'
  exact k2 (II139.shifted p σ a b d l m _ _ _ _ ha nz n A A' B (II140.nextCoeff Q P σ a b d l m aq f n))
