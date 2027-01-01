import ArticleOne.I4BaseDescent
import Mathlib.RingTheory.MvPowerSeries.Inverse
noncomputable section
namespace I4Base.Descent
open MvPowerSeries Finset
open scoped Classical
variable {J σ : Type} [Fintype J] [DecidableEq σ]

def data (D : MvPolynomial σ Alg) (N : J → MvPolynomial σ Alg) (α : Alg) (β : J → Alg) :=
  insert α (univ.image β ∪ coeffs D ∪ univ.biUnion (fun i => coeffs (N i)))

theorem liftData (D : MvPolynomial σ Alg) (N : J → MvPolynomial σ Alg) (α : Alg)
    (β : J → Alg) (hd : D.coeff 0 = 1) (L : IntermediateField ℚ Alg)
    (h : ∀ x ∈ data D N α β, x ∈ L) :
    ∃ (A : MvPolynomial σ L) (P : J → MvPolynomial σ L) (a : L) (b : J → L),
      A.coeff 0 = 1 ∧ MvPolynomial.map (inc L) A = D ∧
      (∀ i, MvPolynomial.map (inc L) (P i) = N i) ∧ inc L a = α ∧ ∀ i, inc L (b i) = β i := by
  obtain ⟨A,u⟩ := descend L D fun x t => h x (by simp [data,t])
  choose P v using fun i => descend L (N i) (fun x t => h x
    (mem_insert_of_mem (mem_union_right _ (mem_biUnion.mpr ⟨i,mem_univ _,t⟩))))
  refine ⟨A,P,⟨α,h α (by simp [data])⟩,
    fun i => ⟨β i,h _ (by simp [data])⟩,?_,u,v,rfl,fun _ => rfl⟩
  apply (inc L).injective
  rw [← MvPolynomial.coeff_map,u,hd,map_one]

theorem classes (L : IntermediateField ℚ Alg) (B : J → MvPowerSeries σ Alg)
    (C : J → MvPowerSeries σ L) (link : ∀ i, MvPowerSeries.map (inc L) (C i) = B i)
    (ind : ∀ c : J → Alg, ∀ P : MvPolynomial σ Alg, (∑ i, c i • B i) = P → ∀ i, c i = 0)
    (c : J → L) (P : MvPolynomial σ L) (e : (∑ i, c i • C i) = P) (i : J) : c i = 0 := by
  apply (inc L).injective
  rw [map_zero]
  apply ind (fun j => inc L (c j)) (MvPolynomial.map (inc L) P) _ i
  apply MvPowerSeries.ext
  intro t
  have z := congrArg (inc L) (congrArg (coeff t) e)
  simp only [map_sum,map_smul,smul_eq_mul,MvPolynomial.coeff_coe,map_mul] at z
  simp only [map_sum,map_smul,smul_eq_mul,MvPolynomial.coeff_coe,MvPolynomial.coeff_map,← link,coeff_map]
  exact z

theorem values (L : IntermediateField ℚ Alg) (B : J → MvPowerSeries σ Alg)
    (C : J → MvPowerSeries σ L) (link : ∀ i, MvPowerSeries.map (inc L) (C i) = B i)
    (n : (σ →₀ ℕ) → ℕ) (a : L) (b : J → L) (i : J) :
    place L (b i) + ∑' x, place L (coeff x (C i)) * place L a ^ n x =
    emb (inc L (b i)) + ∑' x, emb (coeff x (B i)) * emb (inc L a) ^ n x := by
  simp only [← link,coeff_map,place,RingHom.comp_apply]
end I4Base.Descent
