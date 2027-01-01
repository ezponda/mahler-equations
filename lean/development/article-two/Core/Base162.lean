import Core.Scalar162
noncomputable section
namespace II162
open II150 MvPolynomial
variable {K L : Type} [Field K] [NormedField L]
    {l : ℕ} [hp : Fact l.Prime] [NormedAlgebra ℚ_[l] L]
    {j : K →+* L} {I : Type} {G : I → Type}
    (s : Columns l j G) (Ω : Type) [Field Ω]

def baseRing : Subring (MvPolynomial (Fin s.dim) Ω) :=
  (MvPolynomial.rename (R:=Ω) (fun k : Scalar s => k.val)).toRingHom.range

theorem c_mem (a : Ω) : MvPolynomial.C a ∈ baseRing s Ω :=
  ⟨MvPolynomial.C a,by simp⟩

theorem x_mem (k : Fin s.dim) (h : s.order (s.index k).1 = 0) :
    MvPolynomial.X k ∈ baseRing s Ω :=
  ⟨MvPolynomial.X (⟨k,h⟩ : Scalar s),by simp⟩

abbrev Der := {k : Fin s.dim // s.order (s.index k).1 ≠ 0}

theorem generate : ∀ a, a ∈ baseRing s Ω ⊔ Subring.closure
    (Set.range (fun k : Der s => (MvPolynomial.X k.val : MvPolynomial (Fin s.dim) Ω))) := by
  intro a
  induction a using MvPolynomial.induction_on with
  | C x => exact (show baseRing s Ω ≤ _ from le_sup_left) (c_mem s Ω x)
  | add p q hp hq => exact Subring.add_mem _ hp hq
  | mul_X p k ih =>
    apply Subring.mul_mem _ ih
    by_cases h : s.order (s.index k).1 = 0
    · exact (show baseRing s Ω ≤ _ from le_sup_left) (x_mem s Ω k h)
    · apply (show Subring.closure (Set.range (fun k : Der s =>
        (MvPolynomial.X k.val : MvPolynomial (Fin s.dim) Ω))) ≤ _ from le_sup_right)
      exact Subring.subset_closure ⟨⟨k,h⟩,rfl⟩

variable {Ω} [CharZero K] {C E : Type} [Field C] [Field E] [Algebra (ZMod l) C]
theorem baseInject (w : World C Ω E) (gen : scalarGeneric s w)
    (a : MvPolynomial (Fin s.dim) Ω) (h : a ∈ baseRing s Ω) :
    MvPolynomial.eval₂Hom w.inc (point s w) a = 0 → a = 0 := by
  obtain ⟨p,rfl⟩ := h
  have eq : eval₂Hom w.inc (point s w) (rename (fun k : Scalar s => k.val) p) =
      eval₂Hom w.inc (fun k : Scalar s => point s w k.val) p := by
    induction p using MvPolynomial.induction_on with
    | C x => simp
    | add a b ha hb => simp only [map_add,ha,hb]
    | mul_X p k ih => rw [map_mul,map_mul,map_mul,ih,rename_X]; simp
  intro hz
  have z : p = 0 := by
    by_contra hn
    exact gen p hn (eq.symm.trans hz)
  rw [z,map_zero]
end II162
