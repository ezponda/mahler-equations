import ArticleOne.I4BaseExclude
import ArticleOne.I4DispersaGrid
import ArticleOne.I4ContactoIntegralBasis
import ArticleOne.I4DispersaSame
import ArticleOne.I4DispersaSeries
noncomputable section
namespace I4Dispersa
open Finset
open NumberField Real MvPolynomial
open scoped Classical NumberField
namespace Boxes
variable {K : Type} [Field K] [NumberField K] {R d : ℕ}

theorem integer {x : ℤ} {L : ℝ} (h : |(x:ℝ)| ≤ exp L) : IntegralHouse (x:K) L :=
  ⟨x,by simp,fun τ => by simpa using h⟩

theorem basisCost (K : Type) [Field K] [NumberField K] :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (c : I4Contacto.IB K → ℤ) (L : ℝ),
      (∀ i, |(c i:ℝ)| ≤ exp L) → IntegralHouse (lin K c) (L+B) := by
  have le (x : ℝ) : x ≤ exp x := by linarith [Real.add_one_le_exp x]
  let f (z : I4Contacto.IB K × (K →ₐ[ℚ] ℂ)) := ‖z.2 (integralBasis K z.1)‖
  obtain ⟨C,h⟩ := (Set.finite_range f).bddAbove
  let n := Fintype.card (I4Contacto.IB K)
  refine ⟨max C 0 + (n:ℝ),by positivity,?_⟩
  intro c L b
  rw [← add_assoc]
  apply IntegralHouse.sum
  · intro i _
    apply (integer (K:=K) (b i)).mul
    refine ⟨RingOfIntegers.basis K i,by simp,fun τ => ?_⟩
    rw [show ((RingOfIntegers.basis K i):K) = integralBasis K i by simp]
    exact (h (Set.mem_range_self (f:=f) (i,τ))).trans
      ((le_max_left _ _).trans (le _))
  · rw [card_univ]
    exact le _

theorem latticeHouse {B L : ℝ} (bc : ∀ (c : I4Contacto.IB K → ℤ) (T : ℝ),
      (∀ i, |(c i:ℝ)| ≤ exp T) → IntegralHouse (lin K c) (T+B))
    {V : MvPolynomial (Fin R) K} (hv : V ∈ lattice K R d 0 ⌊exp L⌋) :
    V.totalDegree ≤ d ∧ PolyHouse V (L+B) := by
  obtain ⟨c,hc,rfl⟩ := mem_image.mp hv
  refine ⟨polyDeg _,fun t => ?_⟩
  by_cases h : t.degree ≤ d
  · let i : Mon R d := ⟨t,h⟩
    change IntegralHouse ((poly K (fun j => lin K (c j))).coeff i.val) _
    rw [atMon]
    apply bc
    intro j
    obtain ⟨a,b⟩ := memCube.mp (Fintype.mem_piFinset.mp hc i) j
    rw [abs_of_nonneg (by exact_mod_cast a : (0:ℝ) ≤ c i j)]
    exact Int.le_floor.mp b
  · have z : (decode c).coeff t = 0 := by
      by_contra n
      exact h ((le_totalDegree (mem_support_iff.mpr n)).trans (polyDeg _))
    rw [z]
    exact IntegralHouse.zero _

theorem productHouse {P V : MvPolynomial (Fin R) K} {L T : ℝ}
    (a : PolyHouse P L) (b : PolyHouse V T) (g : V.totalDegree ≤ d) :
    PolyHouse (P*V) (L+T+log ((M R d:ℝ)+1)) := by
  intro t
  rw [← polyRec V g,poly,mul_sum,coeff_sum]
  apply IntegralHouse.sum
  · intro i _
    rw [coeff_mul_monomial']
    split
    · exact (a _).mul (b _)
    · exact IntegralHouse.zero _
  · rw [Real.exp_log (by positivity),card_univ,cardMon]
    simp

theorem minus {P V : MvPolynomial (Fin R) K} {L T : ℝ}
    (a : PolyHouse P L) (b : PolyHouse V T) :
    PolyHouse (P-V) (max L T+log 2) := by
  intro t
  rw [coeff_sub]
  obtain ⟨x,e,h⟩ := a t
  obtain ⟨y,f,k⟩ := b t
  refine ⟨x-y,by rw [← e,← f]; rfl,fun τ => ?_⟩
  change ‖τ ((x:K)-(y:K))‖ ≤ _
  rw [map_sub,Real.exp_add,Real.exp_log (by norm_num)]
  exact (norm_sub_le _ _).trans (by
    linarith [(h τ).trans (exp_le_exp.mpr (le_max_left L T)),
      (k τ).trans (exp_le_exp.mpr (le_max_right L T))])
end Boxes
end I4Dispersa
