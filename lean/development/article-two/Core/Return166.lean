import Core.Connect166
noncomputable section
namespace II166
open II105 II106 II108 II150 II151 II153 II155 II156 II161 Finset MvPolynomial
open scoped Classical
variable {K L : Type} [Field K] [CharZero K] [NormedField L]
    {l q m M J v w : ℕ} [hp : Fact l.Prime] [NormedAlgebra ℚ_[l] L]
    {j : K →+* L} {I : Type} {G : I → Type} {N : I → Set (K × K)}
    {t : Data l q I G} {u : Fin m → Index q G N}

open II164 II154 II157 II159 II162
variable {C : Type} [Field C] [Algebra (ZMod l) C] [CharP C l] [IsAlgClosed C]
def Scalar (t : Data l q I G) (j : K →+* L) (N : I → Set (K × K))
    (hq : 2 ≤ q) (s : Setup C q) :=
  ∀ (T : Tags N G) (J : ℕ) (d : Pair l j T J) (a : Model t d), Coherent hq a →
  ∀ (m M : ℕ) (e : Fin m ↪ Window N G q T J), 0 < m → (∀ i, lab (e i).val ≤ M) →
  ∀ (g : Grid t j (fun i => (e i).val) M J) (gp : g.par = a.par)
    (r : LocalRows C g.columns.dim), Represents g a gp r →
    (MvPolynomial.aeval (R:=RatFunc C) r.coords).toRingHom.Finite →
    scalarGeneric g.columns s.world

theorem first (w : Setup C q) (hq : 2 ≤ q) (cop : Nat.Coprime q l) (loc : Local21 t w.world)
    (h : Scalar t j N hq w) : First t j N hq w := by
  let : CharP (O C) l := (CharP.charP_iff_prime_eq_zero hp.out).mpr (by
    rw [← map_natCast w.world.c,CharP.cast_eq_zero,map_zero])
  intro T J d a co m M e hm he g gp r rep fin
  have gen := h T J d a co m M e hm he g gp r rep fin
  exact ⟨gen,firstLevel g a gp r rep w loc cop⟩
variable [Algebra.IsAlgebraic ℚ K] [IsAlgClosed K] [IsAlgClosure ℚ_[l] L]
theorem cor166 (t : Data l q I G) (j : K →+* L) (N : I → Set (K × K))
    (F : ∀ b : Block N, G b.1 → Germ K) (hq : 2 ≤ q) (c : Nat.Coprime q l)
    (tests : II106.tests C t) (s : Setup C q) (loc : Local21 t s.world)
    (nodes : ∀ i, ∀ x ∈ N i, ‖j x.1‖ = 1 ∧ ‖j x.2‖ < 1)
    (sol : ∀ b g, solves t b.1 b.2.val g (F b g))
    (mult : A1 C) (need : Scalar t j N hq s) : Cor312 q N F := by
  exact cor161 t j N F hq c tests s loc nodes sol mult
    (three s hq c tests (two s hq c tests (first s hq c loc need)))
variable [Algebra K ℂ] [Algebra.IsAlgebraic (ZMod l) C] [∀ i, Nonempty (G i)]
theorem main166 (t : Data l q I G) (N : I → Set (K × K))
    (j : K →+* L) (α : K) (mult : A1 C)
    (prop21 : 2 ≤ q → Nat.Coprime q l → tests C t → ∀ s : Setup C q, Local21 t s.world)
    (need : ∀ hq : 2 ≤ q, Nat.Coprime q l → tests C t →
      (∀ i, ∀ x ∈ N i, ‖j x.1‖ = 1 ∧ ‖j x.2‖ < 1) →
      ∀ s : Setup C q, Local21 t s.world → Scalar t j N hq s) :
    Main t N C L j α := by
  apply main164 t N j α mult prop21
  intro h c tests nodes s loc
  exact first s h c loc (need h c tests nodes s loc)
end II166
