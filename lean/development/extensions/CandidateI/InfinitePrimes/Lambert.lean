import CandidateI.InfinitePrimes.Counts

/-! Generalization of the antidiagonal proof in CandidateI.LambertForm. -/
set_option autoImplicit false
noncomputable section
namespace CandidateI.InfinitePrimes
open scoped Classical

/-- `d ∈ M_S`: `d` is positive and all its prime divisors are in `S`. -/
def Smooth (S : Set ℕ) (d : ℕ) := d ≠ 0 ∧ ∀ p, p.Prime → p ∣ d → p ∈ S

variable {F : Type} [NormedField F] [CompleteSpace F]

omit [CompleteSpace F] in
private theorem geom_tail {w : F} (hw : ‖w‖ < 1) :
    HasSum (fun k : ℕ+ => w ^ (k : ℕ)) (w / (1 - w)) := by
  have h1 : HasSum (fun n : ℕ => w ^ (n + 1)) (w / (1 - w)) := by
    have h := (hasSum_geometric_of_norm_lt_one hw).mul_left w
    rw [← div_eq_mul_inv] at h
    convert! h using 1
    funext n
    rw [pow_succ']
  have h2 : HasSum (fun n : ℕ => if n = 0 then (0 : F) else w ^ n) (w / (1 - w)) := by
    rw [← hasSum_nat_add_iff' 1]
    simpa using h1
  have hf : ∀ x ∉ Set.range (fun k : ℕ+ => (k : ℕ)),
      (fun n : ℕ => if n = 0 then (0 : F) else w ^ n) x = 0 := by
    intro x hx
    have x0 : x = 0 := by
      by_contra h
      exact hx ⟨⟨x, Nat.pos_of_ne_zero h⟩, rfl⟩
    simp [x0]
  have h3 := (PNat.coe_injective.hasSum_iff hf).mpr h2
  convert! h3 using 1
  funext k
  simp [PNat.ne_zero]

/-- Indicator of `M_S`. -/
private def smoothInd (S : Set ℕ) (d : ℕ) : F := if Smooth S d then 1 else 0

/-- The double series `Σ_{d ∈ M_S} Σ_{k ≥ 1} z^{dk}`, indexed by pairs of positive integers. -/
private def lambertPair (S : Set ℕ) (z : F) (c : ℕ+ × ℕ+) : F :=
  smoothInd (F := F) S c.1 * z ^ ((c.1 : ℕ) * c.2)

/-- The actual Lambert sum in any of the evaluation fields, including infinite S. -/
theorem hasSum_lambert (S : Set ℕ) {z : F} (hz : ‖z‖ < 1) :
    HasSum (fun d : ℕ => if Smooth S d then z ^ d / (1 - z ^ d) else 0)
      (value z true S) := by
  have ha (d : ℕ) : ‖smoothInd (F := F) S d‖ ≤ 1 := by
    rw [smoothInd]
    split_ifs <;> simp
  have hg : Summable (lambertPair S z) := by
    refine Summable.of_norm_bounded
      (summable_prod_mul_pow 0 (r := ‖z‖) (by simpa using hz)) fun c => ?_
    simp only [lambertPair, norm_mul, norm_pow, pow_zero, one_mul]
    exact mul_le_of_le_one_left (by positivity) (ha _)
  set V := ∑' c, lambertPair S z c with hVdef
  -- the weighted side
  have h1 : HasSum (lambertPair S z ∘ sigmaAntidiagonalEquivProd) V :=
    (sigmaAntidiagonalEquivProd.hasSum_iff).mpr hg.hasSum
  have h2 := h1.sigma (fun n => hasSum_fintype _)
  have term (n : ℕ+) :
      (∑ x : (n : ℕ).divisorsAntidiagonal, (lambertPair S z ∘ sigmaAntidiagonalEquivProd) ⟨n, x⟩)
        = (count true S n : F) * z ^ (n : ℕ) := by
    have e1 : (∑ x : (n : ℕ).divisorsAntidiagonal,
        (lambertPair S z ∘ sigmaAntidiagonalEquivProd) ⟨n, x⟩) =
          ∑ x ∈ (n : ℕ).divisorsAntidiagonal, smoothInd (F := F) S x.1 * z ^ (n : ℕ) := by
      calc (∑ x : (n : ℕ).divisorsAntidiagonal,
            (lambertPair S z ∘ sigmaAntidiagonalEquivProd) ⟨n, x⟩)
          = ∑ x : (n : ℕ).divisorsAntidiagonal,
              (fun p : ℕ × ℕ => smoothInd (F := F) S p.1 * z ^ (n : ℕ)) x.1 := by
            refine Finset.sum_congr rfl fun x _ => ?_
            have hx := (Nat.mem_divisorsAntidiagonal.mp x.2).1
            show smoothInd (F := F) S x.1.1 * z ^ (x.1.1 * x.1.2) = smoothInd (F := F) S x.1.1 * z ^ (n : ℕ)
            rw [hx]
        _ = ∑ x ∈ (n : ℕ).divisorsAntidiagonal, smoothInd (F := F) S x.1 * z ^ (n : ℕ) :=
            Finset.sum_coe_sort ((n : ℕ).divisorsAntidiagonal)
              (fun p : ℕ × ℕ => smoothInd (F := F) S p.1 * z ^ (n : ℕ))
    have hsum : ∑ i ∈ (n : ℕ).divisorsAntidiagonal, smoothInd (F := F) S i.1 =
        ∑ i ∈ (n : ℕ).divisors, smoothInd (F := F) S i :=
      Nat.sum_divisorsAntidiagonal (fun x _ => smoothInd (F := F) S x)
    have hcard : ∑ i ∈ (n : ℕ).divisors, smoothInd (F := F) S i =
        (count true S n : F) := by
      have ind (i : ℕ) (hi : i ∈ (n : ℕ).divisors) :
          smoothInd (F := F) S i =
          if ∀ p, p.Prime → p ∣ i → p ∈ S then 1 else 0 := by
        have nz : i ≠ 0 := (Nat.pos_of_mem_divisors hi).ne'
        simp [smoothInd,Smooth,nz]
      rw [Finset.sum_congr rfl ind, Finset.sum_boole]
      rfl
    rw [e1, ← Finset.sum_mul, hsum, hcard]
  have h3 : HasSum (fun n : ℕ+ =>
      (count true S n : F) * z ^ (n : ℕ)) V := by
    convert! h2 using 1
    funext n
    exact (term n).symm
  have hTS : HasSum (fun n : ℕ =>
      (count true S n : F) * z ^ n) V := by
    rw [← PNat.coe_injective.hasSum_iff]
    · exact h3
    · intro x hx
      have x0 : x = 0 := by
        by_contra h
        exact hx ⟨⟨x, Nat.pos_of_ne_zero h⟩, rfl⟩
      simp [x0,count]
  have hV : value z true S = V := hTS.tsum_eq
  -- the Lambert side
  have fib (d : ℕ+) : HasSum (fun k : ℕ+ => lambertPair S z (d, k))
      (smoothInd (F := F) S d * (z ^ (d : ℕ) / (1 - z ^ (d : ℕ)))) := by
    have hw : ‖z ^ (d : ℕ)‖ < 1 := by
      rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg _) hz d.ne_zero
    have h := (geom_tail hw).mul_left (smoothInd (F := F) S d)
    convert! h using 1
    funext k
    show smoothInd (F := F) S d * z ^ ((d : ℕ) * k) = smoothInd (F := F) S d * (z ^ (d : ℕ)) ^ (k : ℕ)
    rw [pow_mul]
  have h4 : HasSum (fun d : ℕ+ => smoothInd (F := F) S d * (z ^ (d : ℕ) / (1 - z ^ (d : ℕ)))) V :=
    hg.hasSum.prod_fiberwise fib
  rw [hV, ← PNat.coe_injective.hasSum_iff]
  · convert! h4 using 1
    funext d
    simp only [Function.comp_apply, smoothInd]
    split_ifs <;> ring
  · intro x hx
    have x0 : x = 0 := by
      by_contra h
      exact hx ⟨⟨x, Nat.pos_of_ne_zero h⟩, rfl⟩
    rw [x0, ite_eq_right fun h => h.1 rfl]


theorem smooth_finite (S : Finset ℕ) (d : ℕ) : Smooth S d ↔ d ∈ Nat.factoredNumbers S := by
  rw [Nat.mem_factoredNumbers]
  exact ⟨fun h => ⟨h.1,fun p hp => h.2 p (Nat.prime_of_mem_primeFactorsList hp)
    (Nat.dvd_of_mem_primeFactorsList hp)⟩,
    fun h => ⟨h.1,fun p pp pd => h.2 p ((Nat.mem_primeFactorsList h.1).mpr ⟨pp,pd⟩)⟩⟩

end CandidateI.InfinitePrimes
