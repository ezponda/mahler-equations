import ArticleOne.I4DispersaPolar
import ArticleOne.I4DispersaFinite
noncomputable section
namespace I4Dispersa
open Finset
open scoped Classical
open Polynomial
variable {k ι : Type} [Field k] {j N : ℕ}

def form (a : Finset (Fin j → ι)) (c : (Fin j → ι) → k) (V : Fin j → ι → k) :=
  ∑ u ∈ a, c u * polar u V

def W (a : Finset (Fin j → ι)) (c : (Fin j → ι) → k) (v : Fin N → ι → k)
    (m : Multiset ℕ) := ∑ u ∈ a, c u * weightBag u v m

theorem retained (a : Finset (Fin j → ι)) (c : (Fin j → ι) → k) (v : Fin N → ι → k)
    (x : Fin j → Fin N) (h : (j.factorial : k) ≠ 0) :
    W a c v (bag x) ≠ 0 ↔ form a c (v ∘ x) ≠ 0 := by
  have e : W a c v (bag x) = ((fiber j N (bag x)).card : k) * form a c (v ∘ x) := by
    unfold W form
    rw [mul_sum]
    apply sum_congr rfl
    intro u _
    rw [weight_eq,mul_left_comm]
  rw [e,mul_ne_zero_iff]
  exact and_iff_right (multiplicity x h)

def piece (t : ℕ) (a : Finset (Fin j → ι)) (c : (Fin j → ι) → k)
    (v : Fin N → ι → k) : Polynomial k :=
  ∑ u ∈ a, C (c u) * (∏ i, truncG v (u i)) * X^t

theorem pieceCoeff (t : ℕ) (a : Finset (Fin j → ι)) (c : (Fin j → ι) → k)
    (v : Fin N → ι → k) (h : (j.factorial : k) ≠ 0) (n : ℕ) :
    (piece t a c v).coeff n =
    ∑ m ∈ (bags j N).filter (fun m => W a c v m ≠ 0),
      if exponent (t,m) = n then W a c v m else 0 := by
  have e : piece t a c v = ∑ m ∈ bags j N, C (W a c v m) * X^(t+m.sum) := by
    unfold piece
    simp only [fun u => grouped u v h,Finset.mul_sum,Finset.sum_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro m _
    rw [W,map_sum,Finset.sum_mul]
    apply sum_congr rfl
    intro u _
    rw [map_mul,pow_add]
    ring
  rw [e,Polynomial.finsetSum_coeff,Finset.sum_filter]
  apply sum_congr rfl
  intro m _
  rw [C_mul_X_pow_eq_monomial,coeff_monomial]
  by_cases z : W a c v m = 0 <;> simp [z,exponent] <;> rfl
theorem contraction (a : Finset (Fin j → ι)) (c : (Fin j → ι) → k)
    (V : Fin j → ι → k) (s : Fin j) :
    ∃ L : (ι → k) →ₗ[k] k, ∀ w, form a c (Function.update V s w) = L w := by
  let L (u : Fin j → ι) (e : Equiv.Perm (Fin j)) : (ι → k) →ₗ[k] k :=
    (∏ i ∈ univ.erase (e.symm s), V (e i) (u i)) • LinearMap.proj (u (e.symm s))
  refine ⟨∑ u ∈ a, c u • ((j.factorial : k)⁻¹ • ∑ e, L u e), fun w => ?_⟩
  simp only [form,polar,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul]
  apply sum_congr rfl
  intro u _
  congr 1
  congr 1
  apply sum_congr rfl
  intro e _
  rw [← prod_erase_mul _ _ (mem_univ (e.symm s))]
  simp only [L,LinearMap.smul_apply,LinearMap.proj_apply,smul_eq_mul,
    Equiv.apply_symm_apply,Function.update_self]
  congr 1
  apply prod_congr rfl
  intro i hi
  rw [Function.update_of_ne (show e i ≠ s from fun h =>
    (mem_erase.mp hi).1 (e.injective (h.trans (e.apply_symm_apply s).symm)))]
theorem row (a : Finset (Fin j → ι)) (c : (Fin j → ι) → k)
    (v : Fin N → ι → k) (x : Fin j → Fin N) (s : Fin j) (h : (j.factorial : k) ≠ 0) :
    ∃ L : (ι → k) →ₗ[k] k, ∀ n : Fin N,
      W a c v (bag (Function.update x s n)) ≠ 0 ↔ L (v n) ≠ 0 := by
  obtain ⟨L,hl⟩ := contraction a c (v ∘ x) s
  refine ⟨L,fun n => ?_⟩
  have e : v ∘ Function.update x s n = Function.update (v ∘ x) s (v n) := by
    funext i
    by_cases hi : i = s <;> simp [hi]
  rw [retained _ _ _ _ h,e,hl]

theorem hit (a : Finset (Fin j → ι)) (c : (Fin j → ι) → k)
    (v : Fin N → ι → k) (h : (j.factorial : k) ≠ 0)
    (span : ∀ L : (ι → k) →ₗ[k] k, L ≠ 0 → ∃ n, L (v n) ≠ 0)
    (V : Fin j → ι → k) (nz : form a c V ≠ 0) :
    ∃ x : Fin j → Fin N, W a c v (bag x) ≠ 0 := by
  have fill (S : Finset (Fin j)) : ∃ U, form a c U ≠ 0 ∧ ∀ i ∈ S, ∃ n, U i = v n := by
    induction S using Finset.induction_on with
    | empty => exact ⟨V,nz,by simp⟩
    | @insert s S hs ih =>
      obtain ⟨U,hu,mem⟩ := ih
      obtain ⟨L,hl⟩ := contraction a c U s
      have ne : L ≠ 0 := by
        intro z
        have := hl (U s)
        simp [z] at this
        exact hu this
      obtain ⟨n,hn⟩ := span L ne
      refine ⟨Function.update U s (v n),by rwa [hl],?_⟩
      intro i hi
      by_cases e : i = s
      · exact ⟨n,by simp [e]⟩
      rw [Function.update_of_ne e]
      exact mem i ((mem_insert.mp hi).resolve_left e)
  obtain ⟨U,hu,mem⟩ := fill univ
  choose x hx using fun i => mem i (mem_univ i)
  refine ⟨x,(retained a c v x h).mpr ?_⟩
  rwa [show v ∘ x = U from (funext hx).symm]
end I4Dispersa
