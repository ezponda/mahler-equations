import Exact.Convergence
import Lattices.Cover

/-! Exact coefficients of the revised paper. No finite-point
specialization or decision procedure for solvability enters. -/
noncomputable section
namespace Lattice
open ArticleI Polynomial
open scoped Classical

theorem poly_count (F : Type) [Field F] [Countable F] : Countable (Polynomial F) := by
  let : Countable (ℕ →₀ F) := (Finsupp.graph_injective _ _).countable
  apply Function.Injective.countable (f := fun p : Polynomial F =>
    AddMonoidAlgebra.coeff p.toFinsupp)
  intro p q eq
  exact Polynomial.ext (fun n => DFunLike.congr_fun eq n)

theorem mv_count (F σ : Type) [Field F] [Countable F] [Countable σ] :
    Countable (MvPolynomial σ F) := by
  let : Countable (σ →₀ ℕ) := (Finsupp.graph_injective _ _).countable
  apply Function.Injective.countable (f := fun p : MvPolynomial σ F =>
    (AddMonoidAlgebra.coeff p).graph)
  intro a b h
  exact MvPolynomial.ext _ _ fun l => DFunLike.congr_fun
    (Finsupp.graph_injective (σ →₀ ℕ) F h) l

theorem K_count : Countable K := by
  let : Algebra.IsAlgebraic ℚ K := algebraicClosure.isAlgebraic ℚ ℂ
  let : Countable (Polynomial ℚ) := poly_count _
  have sub : (Set.univ : Set K) ⊆ ⋃ p : Polynomial ℚ, (↑(p.aroots K).toFinset : Set K) := by
    intro x _
    obtain ⟨p,hp,e⟩ := Algebra.IsAlgebraic.isAlgebraic (R := ℚ) x
    exact Set.mem_iUnion.mpr ⟨p,Multiset.mem_toFinset.mpr (Polynomial.mem_aroots.mpr ⟨hp,e⟩)⟩
  exact Set.countable_univ_iff.mp
    ((Set.countable_iUnion (fun p : Polynomial ℚ => (p.aroots K).toFinset.countable_toSet)).mono sub)

abbrev FiniteSolutions := {f : Series // ∃ S, SolutionOn S f}
abbrev Data := Σ S : Alphabet, MvPolynomial S K × Polynomial K × Polynomial K

def representsData (f : FiniteSolutions) (d : Data) :=
  PrimeSet d.1 ∧ PowerSeries.constantCoeff f.val = 0 ∧ d.2.1 ≠ 0 ∧
    Represents (applyOp d.1 d.2.1 f.val) d.2.2.1 d.2.2.2

theorem solutions_count : Countable FiniteSolutions := by
  let : Countable K := K_count
  let : Countable (Polynomial K) := poly_count _
  let : ∀ S : Alphabet, Countable (MvPolynomial S K) := fun _ => mv_count _ _
  have exists_data : ∀ f : FiniteSolutions, ∃ d : Data, representsData f d := by
    intro f
    obtain ⟨S,hs,h0,P,hp,_,N,D,rep,_⟩ := f.property
    exact ⟨⟨S,P,N,D⟩,hs,h0,hp,rep⟩
  choose r hr using exists_data
  apply Function.Injective.countable (f := r)
  intro f g e
  have hf := hr f
  rw [e] at hf
  obtain ⟨hs,h0,hp,hD,hf⟩ := hf
  obtain ⟨_,hg,_,_,he⟩ := hr g
  apply Subtype.ext
  apply uniqueness hs hp (h0.trans hg.symm)
  have dn : ((r g).2.2.2 : Series) ≠ 0 := by
    intro z
    have d := Polynomial.coe_injective K (z.trans (show ((0 : Polynomial K) : Series) = 0 by simp).symm)
    exact hD (by rw [d,eval_zero])
  exact mul_left_cancel₀ dn (hf.trans he.symm)

def evaluation (α : K) (f : FiniteSolutions) : ℂ :=
  ∑' n, ArticleI.term f.val (embed α) n
def F (α : K) := IntermediateField.adjoin K (Set.range (evaluation α))

theorem generators_exact {α : K} (ha : InDisc α) (x : ℂ) :
    x ∈ Set.range (evaluation α) ↔
      ∃ (S : Alphabet) (f : Series), SolutionOn S f ∧ HasSum (ArticleI.term f (embed α)) x := by
  constructor
  · rintro ⟨f,rfl⟩
    obtain ⟨S,h⟩ := f.property
    exact ⟨S,_,h,(converges h _ ha.2).of_norm.hasSum⟩
  · rintro ⟨S,f,h,s⟩
    exact ⟨⟨f,S,h⟩,s.tsum_eq⟩

theorem F_count (α : K) : Countable (F α) := by
  let : Countable K := K_count
  let : Countable FiniteSolutions := solutions_count
  let A := Set.range (evaluation α)
  let : Countable A := Set.countable_coe_iff.mpr (Set.countable_range _)
  let : Countable (MvPolynomial A K) := mv_count _ _
  let r : MvPolynomial A K × MvPolynomial A K → ℂ :=
    fun p => MvPolynomial.aeval (Subtype.val : A → ℂ) p.1 /
             MvPolynomial.aeval (Subtype.val : A → ℂ) p.2
  apply Set.countable_coe_iff.mpr
  apply (Set.countable_range r).mono
  intro x hx
  obtain ⟨a,b,eq⟩ := (IntermediateField.mem_adjoin_iff K (S := A) x).mp hx
  exact ⟨(a,b),eq.symm⟩

theorem reciprocal {b : ℕ} (hb : 2 ≤ b) : InDisc (1/(b:K)) := by
  have gt : 1 < (b:ℝ) := by exact_mod_cast (show 1 < b by omega)
  constructor
  · exact div_ne_zero one_ne_zero (Nat.cast_ne_zero.mpr (by omega))
  · rw [map_div₀,map_one,map_natCast,norm_div,norm_one,Complex.norm_natCast]
    exact (div_lt_one (by linarith)).mpr gt
end Lattice
