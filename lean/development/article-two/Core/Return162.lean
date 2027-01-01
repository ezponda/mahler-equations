import Core.Pull162
import Core.Affine162
import Core.Base162
import Core.Rank162
import Core.Tower162
import Core.Shift162
noncomputable section
namespace II162
open II105 II106 II108 II150 II151 II153 II155 II156 II161 Finset MvPolynomial
open scoped Classical
variable {K L : Type} [Field K] [CharZero K] [NormedField L]
    {l q m M J v w : ℕ} [hp : Fact l.Prime] [NormedAlgebra ℚ_[l] L]
    {j : K →+* L} {I : Type} {G : I → Type} {N : I → Set (K × K)}
    {t : Data l q I G} {u : Fin m → Index q G N}

open II154 II159
variable {R : Subring K}

open II157 II119

variable {T : Tags N G} {d : Pair l j T J} {C : Type} [Field C] [Algebra (ZMod l) C]
    {s : Columns l j G} {i : Fin s.count}

variable (g : Grid t j u M J) (a : Model t d) (gp : g.par = a.par)
    (r : LocalRows C g.columns.dim) (rep : Represents g a gp r)
    (w : Setup C q) [CharP C l]
omit [CharZero K] in
theorem plus_zero {A : Type} [CommRing A] (x : Fin s.dim → A) :
    plus s x 0 = x := by
  have E (i : Fin s.count) : vec s (0 : Fin s.dim → A) i = 0 := by ext; simp [vec]
  funext k
  rw [plus,E,add_zero,vec,WittVector.coeff_mk,dite_eq_left (s.index k).2.isLt]
  exact congrArg x (s.index.symm_apply_apply k)

include rep in
theorem translate (co : Coherent w.a.pos a) (cop : Nat.Coprime q l) (test : tests C t)
    (gen : scalarGeneric g.columns w.world) :
    kernels g.columns w.world (r.sys 0) ⊆ stabilizer g.columns w.world := by
  let X := point g.columns w.world
  have H (b : ℕ) (k : Fin g.columns.dim → O C)
      (hk : (II150.step g.columns w.world (r.sys 0))^[b] k = 0) :
      ∀ P : Alg g.columns C,
        eval₂Hom (inc C) (plus g.columns X (inc C ∘ k)) P = 0 ↔
        eval₂Hom (inc C) X P = 0 := by
    induction b generalizing k with
    | zero =>
      change k = 0 at hk
      subst k
      rw [show inc C ∘ (0 : Fin g.columns.dim → O C) = 0 from funext fun _ => map_zero _,
        plus_zero]
      exact fun _ => Iff.rfl
    | succ b ih =>
      rw [Function.iterate_succ_apply] at hk
      apply reflect
      apply transfer g a gp r rep w co cop test gen
      unfold X
      rw [translateAct g a gp r rep w co]
      exact ih _ hk
  intro k hk
  obtain ⟨b,_,h⟩ := hk
  intro y hy P hP
  rw [← eval_trans]
  apply hy
  rw [eval_trans]
  exact (H b k h P).mpr hP

variable [IsAlgClosed C]
def Two (t : Data l q I G) (j : K →+* L) (N : I → Set (K × K))
    (hq : 2 ≤ q) (s : Setup C q) :=
  ∀ (T : Tags N G) (J : ℕ) (d : Pair l j T J) (a : Model t d), Coherent hq a →
  ∀ (m M : ℕ) (e : Fin m ↪ Window N G q T J), 0 < m → (∀ i, lab (e i).val ≤ M) →
  ∀ (g : Grid t j (fun i => (e i).val) M J) (gp : g.par = a.par)
    (r : LocalRows C g.columns.dim), Represents g a gp r →
    (MvPolynomial.aeval (R:=RatFunc C) r.coords).toRingHom.Finite →
    scalarGeneric g.columns s.world ∧ dense (kernels g.columns s.world (r.sys 0))

omit [IsAlgClosed C] in
theorem three (hq : 2 ≤ q) (cop : Nat.Coprime q l) (test : tests C t)
    (h : Two t j N hq w) : Three t j N hq w := by
  intro T J d a co m M e hm he g gp r rep fin
  obtain ⟨u,v⟩ := h T J d a co m M e hm he g gp r rep fin
  exact ⟨u,v,translate g a gp r rep w co cop test⟩

variable [Algebra.IsAlgebraic ℚ K] [IsAlgClosed K] [IsAlgClosure ℚ_[l] L]
variable [Algebra K ℂ] [Algebra.IsAlgebraic (ZMod l) C] [∀ i, Nonempty (G i)]
theorem main162 (t : Data l q I G) (N : I → Set (K × K))
    (j : K →+* L) (α : K) (mult : A1 C)
    (prop21 : 2 ≤ q → Nat.Coprime q l → tests C t → ∀ s : Setup C q, Local21 t s.world)
    (need : ∀ hq : 2 ≤ q, Nat.Coprime q l → tests C t →
      (∀ i, ∀ x ∈ N i, ‖j x.1‖ = 1 ∧ ‖j x.2‖ < 1) →
      ∀ s : Setup C q, Local21 t s.world → Two t j N hq s) :
    Main t N C L j α := by
  apply main161 t N j α mult prop21
  intro h c tests nodes s loc
  exact three s h c tests (need h c tests nodes s loc)
