import Core.Scalar184
import Core.Reindex184
import Core.Clear184
import Core.Class184
noncomputable section
namespace II184
open II106 II108 II183 PowerSeries
open scoped Classical
variable {K Ω : Type} [Field K] [CharZero K] [NormedField Ω] [Algebra K Ω] {l q : ℕ} [Fact l.Prime]
    {I : Type} {G : I → Type} (t : Data l q I G) (N : I → Set (K × K))
    (α : K) (F : ∀ b : Block N, G b.1 → Germ K)
    {m : ℕ} (z : Fin m → Index q G N) (level : Fin m → ℕ)

def ConjectureL (K : Type) [Field K] [CharZero K] [IsAlgClosed K] [Algebra.IsAlgebraic ℚ K]
    [Algebra K ℂ] :=
  ∀ (D : Finset ℕ), (∀ d ∈ D, 2 ≤ d) → ∀ (m : ℕ) (U : Fin m → PowerSeries K),
    (∀ i, InClass D (U i)) → ∀ α : K, 0 < ‖algebraMap K ℂ α‖ → ‖algebraMap K ℂ α‖ < 1 →
      LiftAt α ℂ U

theorem scalarLift (hq : 2 ≤ q) (sc : ∀ i, Scalar N (z i))
    (h : Lifting t N α F z level Ω hq) :
    LiftAt α Ω (fun i => formal N F hq (level i) (z i)) := by
  intro P hp
  simp only [formalValue] at hp
  obtain ⟨H,_,Q,_,e,hQ⟩ := h P hp
  obtain ⟨A,u,v⟩ := II184.clear α _ Q hQ
  obtain ⟨n,f,R,hR,g⟩ := reindex α _ _ P A (u.trans e) v
  exact ⟨n,_,fun j => descendant t N F z level hq sc H (f j),R,hR,g⟩

theorem covered [Algebra K ℂ] (hq : 2 ≤ q) (sc : ∀ i, Scalar N (z i))
    (sol : ∀ b g, solves t b.1 b.2.val g (F b g)) :
    ∃ D : Finset ℕ, (∀ d ∈ D, 2 ≤ d) ∧
      ∀ i, InClass D (formal N F hq (level i) (z i)) := by
  let D := Finset.univ.biUnion fun i => (alphabet t (z i).val.1.1).image (q * ·)
  have bd : ∀ d ∈ D, 2 ≤ d := by
    intro d hd
    obtain ⟨i,_,h⟩ := Finset.mem_biUnion.mp hd
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp h
    exact II107.letter t _ hq _ ha
  refine ⟨D,bd,fun i => ?_⟩
  rw [formal,plainTag N F (z i) (sc i)]
  apply inClass t _ _ _ _ (sol _ _) hq _ (Nat.mul_pos (pow_pos (by omega) _) (z i).property.1) bd
  intro d hd
  exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,Finset.mem_image.mpr ⟨d,hd,rfl⟩⟩
end II184
namespace II184
open II183
open II106 II107 II108 Filter A152
variable {K Ω : Type} [Field K] [CharZero K] [NormedField Ω] [Algebra K Ω] {l q : ℕ} [Fact l.Prime]
    {I : Type} {G : I → Type}
    {L C : Type} [NormedField L] [Field C] [IsAlgClosed C] [CharP C l]
    [Algebra (ZMod l) C]

variable [NormedAlgebra ℚ_[l] L] [IsAlgClosure ℚ_[l] L]
    [Algebra.IsAlgebraic (ZMod l) C] [IsAlgClosed K] [Algebra.IsAlgebraic ℚ K]
    [CompleteSpace Ω] {p : ℕ} [Fact p.Prime] [NormedAlgebra ℚ_[p] Ω] [IsUltrametricDist Ω]
theorem scalarCase [Algebra K ℂ] (t : Data l q I G) (N : I → Set (K × K))
    (j : K →+* L) (α : K) (hK : ∀ t, KollarStatement C (Option (Fin t)))
    (hL : ∀ t, HilbertLowerStatement C (Option (Fin t)))
    (hq : 2 ≤ q) (cop : Nat.Coprime q l) (test : tests C t)
    (ha : 0 < ‖algebraMap K ℂ α‖) (hz : ‖algebraMap K ℂ α‖ < 1)
    (perm : ∀ i, ∀ x ∈ N i, ‖j x.1‖ = 1 ∧ ‖j x.2‖ < 1)
    (F : ∀ b : Block N, G b.1 → Germ K)
    (sol : ∀ b g, solves t b.1 b.2.val g (F b g))
    (m : ℕ) (z : Fin m → Index q G N) (level : Fin m → ℕ)
    (sc : ∀ i, Scalar N (z i)) :
    (∃ D : Finset ℕ, (∀ d ∈ D, 2 ≤ d) ∧ ∀ i, InClass D (formal N F hq (level i) (z i))) ∧
    LiftAt α ℂ (fun i => formal N F hq (level i) (z i)) :=
  ⟨covered t N F z level hq sc sol,scalarLift t N α F z level hq sc
    (cor51 t N j α hK hL hq cop test ha hz perm F sol m z level)⟩
end II184
