import Core.Ambient155
import Core.Sigma155
noncomputable section
namespace II155
open II150 II106 II154
variable (C : Type) [Field C] {q : ℕ}
def i := algebraMap (RatFunc C) (O C)
def con := (i C).comp RatFunc.C
def arg : O C := i C RatFunc.X
theorem trans (P : Polynomial C) (h : P.eval₂ (con C) (arg C) = 0) : P = 0 := by
  by_contra hn
  apply RatFunc.transcendental_X (K:=C)
  refine ⟨P,hn,(i C).injective ?_⟩
  rw [map_zero,Polynomial.aeval_def,Polynomial.hom_eval₂]
  exact h

structure Setup (q : ℕ) where
  a : Action C q
  σ : O C ≃+* O C
  comm : ∀ z, inc C (σ z) = a.τ (inc C z)

theorem setup (hq : 2 ≤ q) : Nonempty (Setup C q) := by
  obtain ⟨a⟩ := action C q hq
  obtain ⟨σ,h⟩ := II155.restrict C (E C) q hq (inc C) a.τ.toRingHom (by
    intro z
    rw [inc_C]
    change a.τ _ = _
    rw [a.series,PowerSeries.expand_C]) (by
    rw [inc_X]
    change a.τ _ = _
    rw [a.series,PowerSeries.expand_X,map_pow])
  exact ⟨⟨a,σ,h⟩⟩

variable {C}
def Setup.world (s : Setup C q) : World C (O C) (E C) where
  c := con C
  x := arg C
  σ := s.σ
  inc := inc C
  ps := ps C
  inj := ps_injective C
  atX := (inc_X C).symm
  atC := fun z => (inc_C C z).symm
  transcendental := trans C
  exponent := q
  move := by
    apply (inc C).injective
    have e : inc C (arg C) = _ := inc_X C
    rw [s.comm,map_pow,e,s.a.series,PowerSeries.expand_X,map_pow]
  fix := by
    intro z
    apply (inc C).injective
    have e : inc C (con C z) = _ := inc_C C z
    rw [s.comm,e,s.a.series,PowerSeries.expand_C]

theorem Setup.fixed [IsAlgClosed C] (s : Setup C q) (n : ℕ) (hn : 0 < n)
    (x : O C) (hx : (s.σ.toRingHom^n) x = x) : ∃ c, x = con C c := by
  have e : (s.a.τ.toRingHom^n) (inc C x) = inc C ((s.σ.toRingHom^n) x) := by
    clear hx hn
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ',pow_succ' s.σ.toRingHom,mulApp,mulApp,ih]
      exact (s.comm _).symm
  obtain ⟨c,h⟩ := s.a.fixed n hn (inc C x) (by rw [e,hx])
  exact ⟨c,(inc C).injective (h.trans (inc_C C c).symm)⟩

variable {K L : Type} [Field K] [CharZero K] [NormedField L]
    {l : ℕ} [hp : Fact l.Prime] [NormedAlgebra ℚ_[l] L]
    {I : Type} {G : I → Type} [Algebra (ZMod l) C]
    [CharP C l] [IsAlgClosed C] [Algebra K ℂ] [Algebra.IsAlgebraic ℚ K] [IsAlgClosed K]
    [Algebra.IsAlgebraic (ZMod l) C] [IsAlgClosure ℚ_[l] L] [∀ i, Nonempty (G i)]
theorem main155 (t : Data l q I G) (N : I → Set (K × K))
    (j : K →+* L) (α : K) (mult : A1 C)
    (prop21 : 2 ≤ q → Nat.Coprime q l → tests C t → ∀ s : Setup C q, Local21 t s.world)
    (need : 2 ≤ q → Nat.Coprime q l → tests C t →
      (∀ i, ∀ x ∈ N i, ‖j x.1‖ = 1 ∧ ‖j x.2‖ < 1) →
      ∀ s : Setup C q, Local21 t s.world → Remaining t s.world j N) :
    Main t N C L j α := by
  by_cases h : 2 ≤ q
  · obtain ⟨s⟩ := setup C h
    exact main154 t s.world N j α mult (fun a b c => prop21 a b c s)
      fun a b c d => need a b c d s (prop21 a b c s)
  · exact II117.main117 C L t N j α fun hq => (h hq).elim
