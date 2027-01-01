import ArticleOne.I4DispersaRatio
import ArticleOne.I4DispersaSeries
noncomputable section
namespace I4Dispersa
open Finset
open ArticleI MvPowerSeries
open scoped Classical
variable {S : Alphabet} {k ι R : Type} [Field k] [CommRing R] {N q : ℕ}

abbrev primes (S : Alphabet) : S → ℕ := Subtype.val
theorem logIndex (hs : PrimeSet S) (a : S →₀ ℕ) :
    Real.log (index S a) = weight (primes S) a := by
  rw [index,Nat.cast_prod,Real.log_prod]
  · simp [weight,primes,Real.log_pow]
  · intro i _
    exact_mod_cast pow_ne_zero (a i) (hs i i.property).ne_zero

def decode (S : Alphabet) (q n : ℕ) : Pair S :=
  let a := Function.invFun (index S) n
  (a.mapRange (fun i => i%q) (Nat.zero_mod _),a.mapRange (fun i => i/q) (Nat.zero_div _))
def encode (S : Alphabet) (q : ℕ) (x : Pair S) := index S (x.1 + q • x.2)

theorem left (hs : PrimeSet S) (x : Pair S) (h : ∀ i, x.1 i < q) :
    decode S q (encode S q x) = x := by
  unfold decode encode
  rw [Function.leftInverse_invFun (indexInj hs)]
  apply Prod.ext
  · ext i
    simp [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (h i)]
  · ext i
    simp [Nat.add_mul_div_left _ _ (Nat.zero_lt_of_lt (h i)),
      Nat.div_eq_of_lt (h i)]

theorem right (hs : PrimeSet S) (hq : 0 < q) (a : S →₀ ℕ) :
    let x := decode S q (index S a)
    (∀ i, x.1 i < q) ∧ x.1 + q • x.2 = a := by
  unfold decode
  rw [Function.leftInverse_invFun (indexInj hs)]
  exact ⟨fun i => Nat.mod_lt _ hq, Finsupp.ext fun i => Nat.mod_add_div (a i) q⟩

def cut {A : Type} [Semiring A] (C : ι → MvPowerSeries S A) (U : ℝ) (n : ℕ) : ι → A :=
  if ∃ a, index S a = n ∧ U ≤ weight (primes S) a then
    fun i => coeff (Function.invFun (index S) n) (C i) else 0

theorem cut_at (hs : PrimeSet S) (C : ι → MvPowerSeries S k) {U : ℝ} (a : S →₀ ℕ)
    (ha : U ≤ weight (primes S) a) :
    cut C U (index S a) = fun i => coeff a (C i) := by
  unfold cut
  rw [if_pos ⟨a,rfl,ha⟩,Function.leftInverse_invFun (indexInj hs)]

theorem cut_map (C : ι → MvPowerSeries S R) (U : ℝ) (n : ℕ) (red : R →+* k) :
    (fun i => red (cut C U n i)) = cut (fun i => MvPowerSeries.map red (C i)) U n := by
  unfold cut
  split <;> simp [coeff_map] <;> rfl

def combo (C : ι → MvPowerSeries S k) (lin : (ι → k) →ₗ[k] k) : MvPowerSeries S k :=
  fun a => lin (fun i => coeff a (C i))

def omegaSet (C : ι → MvPowerSeries S k) (U : ℝ) (lin : (ι → k) →ₗ[k] k) (N : ℕ) :=
  univ.filter (fun n : Fin N => lin (cut C U n.val) ≠ 0)

def Cutoff (L : ℝ) (N : ℕ) := ∀ n : ℕ, 0 < n → (n < N ↔ Real.log n ≤ L)

theorem member (hs : PrimeSet S) (hq : 0 < q)
    (C : ι → MvPowerSeries S k) (lin : (ι → k) →ₗ[k] k)
    {U L : ℝ} (cap : Cutoff L N) (n : Fin N) (hn : n ∈ omegaSet C U lin N) :
    Inside (primes S) (combo C lin) q U L (decode S q n.val) ∧
      encode S q (decode S q n.val) = n.val := by
  have nz := (mem_filter.mp hn).2
  unfold cut at nz
  split at nz
  · rename_i h
    obtain ⟨a,e,ha⟩ := h
    rw [← e,Function.leftInverse_invFun (indexInj hs)] at nz
    have le := (cap _ (indexPos hs a)).mp (e.symm ▸ n.isLt)
    rw [logIndex hs] at le
    rw [← e]
    obtain ⟨r,re⟩ := right hs hq a
    unfold Inside encode
    rw [re]
    exact ⟨⟨r,ha,le,nz⟩,rfl⟩
  · simp at nz
theorem fullImage (hs : PrimeSet S) (C : ι → MvPowerSeries S k)
    (lin : (ι → k) →ₗ[k] k) {U L : ℝ} (cap : Cutoff L N)
    (x : Pair S) (hx : Inside (primes S) (combo C lin) q U L x) :
    x ∈ (omegaSet C U lin N).image (fun n => decode S q n.val) := by
  let a := x.1 + q • x.2
  have lt : index S a < N := (cap _ (indexPos hs a)).mpr
    (by rw [logIndex hs]; exact hx.2.2.1)
  refine mem_image.mpr ⟨⟨index S a,lt⟩,mem_filter.mpr ⟨mem_univ _,?_⟩,left hs x hx.1⟩
  change lin (cut C U (index S a)) ≠ 0
  rw [cut_at hs _ a hx.2.1]
  exact hx.2.2.2
end I4Dispersa
