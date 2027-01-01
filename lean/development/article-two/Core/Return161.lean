import Core.Solve161
noncomputable section
namespace II161
open II105 II106 II107 II108 II150 II151 II153 Finset PowerSeries
open scoped Classical
variable {K L : Type} [Field K] [CharZero K] [NormedField L]
    {l q m M J v w : ℕ} [hp : Fact l.Prime] [NormedAlgebra ℚ_[l] L]
    {j : K →+* L} {I : Type} {G : I → Type} {N : I → Set (K × K)}
    {t : Data l q I G} {u : Fin m → Index q G N}

open II154 II159
variable {R : Subring K}

open II157 II119

variable {T : Tags N G} {d : Pair l j T J}
open II155 II156
variable {C : Type} [Field C] [Algebra (ZMod l) C] [CharP C l] [IsAlgClosed C]
structure Geometric (g : Grid t j u M J) (s : Setup C q) (r : LocalRows C g.columns.dim) : Prop where
  scalar : scalarGeneric g.columns s.world
  density : dense (kernels g.columns s.world (r.sys 0))
  translation : scalarGeneric g.columns s.world →
    kernels g.columns s.world (r.sys 0) ⊆ stabilizer g.columns s.world

def Three (t : Data l q I G) (j : K →+* L) (N : I → Set (K × K))
    (hq : 2 ≤ q) (s : Setup C q) :=
  ∀ (T : Tags N G) (J : ℕ) (d : Pair l j T J) (a : Model t d), Coherent hq a →
  ∀ (m M : ℕ) (e : Fin m ↪ Window N G q T J), 0 < m → (∀ i, lab (e i).val ≤ M) →
  ∀ (g : Grid t j (fun i => (e i).val) M J) (gp : g.par = a.par)
    (r : LocalRows C g.columns.dim), Represents g a gp r →
    (MvPolynomial.aeval (R:=RatFunc C) r.coords).toRingHom.Finite → Geometric g s r

variable [Algebra.IsAlgebraic ℚ K] [IsAlgClosed K] [IsAlgClosure ℚ_[l] L]
theorem cor161 (t : Data l q I G) (j : K →+* L) (N : I → Set (K × K))
    (F : ∀ b : Block N, G b.1 → Germ K) (hq : 2 ≤ q) (c : Nat.Coprime q l)
    (tests : II106.tests C t) (s : Setup C q) (loc : Local21 t s.world)
    (nodes : ∀ i, ∀ x ∈ N i, ‖j x.1‖ = 1 ∧ ‖j x.2‖ < 1)
    (sol : ∀ b g, solves t b.1 b.2.val g (F b g))
    (mult : A1 C) (need : Three t j N hq s) : Cor312 q N F := by
  have ne : (q : C) ≠ 0 := by
    rw [Ne,CharP.cast_eq_zero_iff C l]
    exact hp.out.coprime_iff_not_dvd.mp c.symm
  apply II150.cor312 mult loc hq ne (j:=j)
  apply II151.assemble hq
  apply II153.plan
  intro T J
  obtain ⟨d⟩ := pairExists (l:=l) nodes T J
  obtain ⟨a,co⟩ := coherent (t:=t) hq d
  have open3 : Missing a s := by
    intro m M e hm he g gp r rep
    have fin := systemFinite g a gp r rep c tests
    have H := need T J d a co m M e hm he g gp r rep fin
    exact ⟨fin,H.scalar,H.density,H.translation H.scalar⟩
  obtain ⟨B,h⟩ := ready a s (II159.build hq a co s open3)
  refine ⟨a.par,B,?_⟩
  intro m D M e hm hD hM g gp
  refine ⟨rows g a gp (fun i => (e i).property.1) (fun i => (e i).property.2)
    ?_ F sol,h m D M e hm hD hM g gp⟩
  exact fun _ _ he => e.injective (Subtype.ext he)

variable [Algebra K ℂ] [Algebra.IsAlgebraic (ZMod l) C] [∀ i, Nonempty (G i)]
theorem main161 (t : Data l q I G) (N : I → Set (K × K))
    (j : K →+* L) (α : K) (mult : A1 C)
    (prop21 : 2 ≤ q → Nat.Coprime q l → tests C t → ∀ s : Setup C q, Local21 t s.world)
    (need : ∀ hq : 2 ≤ q, Nat.Coprime q l → tests C t →
      (∀ i, ∀ x ∈ N i, ‖j x.1‖ = 1 ∧ ‖j x.2‖ < 1) →
      ∀ s : Setup C q, Local21 t s.world → Three t j N hq s) :
    Main t N C L j α := by
  apply II117.main117 C L t N j α
  intro h c tests nodes F sol
  obtain ⟨s⟩ := setup C h
  have H := prop21 h c tests s
  exact cor161 t j N F h c tests s H nodes sol mult (need h c tests nodes s H)
