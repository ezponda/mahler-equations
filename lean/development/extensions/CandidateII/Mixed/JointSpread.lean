import CandidateII.Mixed.JointActual
import Core.Main204

/-!
# The reduced contact step of Lemma `mixed:transport`

* `joint_test`: the evaluation at `x` and independent coordinates of a nonzero polynomial over `C`
  is nonzero.
* `joint_spread`: a nonzero polynomial over `C` in `x` and finitely many reduced joint series has a
  nonzero power series as value. This is the only use of Lemma `mixed:gluing` in the contact step of
  Lemma `mixed:transport`.
* `joint_reduced_contact`: the multiplicity estimate (Theorem A.1, stable `II204.provider`) for the
  reduced joint series. The finite system satisfied by these series (joint
  analogue of Lemma `norm:size`) is a **hypothesis** here. `JointContact` proves the contact bound
  without it.
-/

set_option autoImplicit false

noncomputable section
namespace CandidateII.Mixed

open II105 II106 II108 II150 II153 II155 II156 II161 II154 II159 II162 II157 MvPolynomial

/-- The reduced evaluation at `x` and independent coordinates over `Ω` of a nonzero polynomial
over `C` is nonzero. -/
theorem joint_test {𝕜 : Type} [Field 𝕜] {q : ℕ} (w : Setup 𝕜 q) {Key : Type} (x : Key → E 𝕜)
    (h : Function.Injective (eval₂Hom (inc 𝕜) x)) :
    Function.Injective (eval₂Hom ((inc 𝕜).comp w.world.c)
      (fun o : Option Key => o.elim (inc 𝕜 w.world.x) x)) := by
  let φ : Polynomial 𝕜 →+* O 𝕜 := Polynomial.eval₂RingHom w.world.c w.world.x
  have hφ : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    exact fun P hP => w.world.transcendental P hP
  let e := optionEquivRight 𝕜 Key
  have ev : ∀ P : MvPolynomial (Option Key) 𝕜, eval₂Hom ((inc 𝕜).comp w.world.c)
      (fun o : Option Key => o.elim (inc 𝕜 w.world.x) x) P =
        eval₂Hom (inc 𝕜) x (MvPolynomial.map φ (e P)) := by
    intro P
    induction P using MvPolynomial.induction_on with
    | C c => simp [e, φ]
    | add P Q hP hQ => simp only [map_add, hP, hQ]
    | mul_X P o hP =>
      rw [map_mul, map_mul, map_mul, map_mul, hP]
      congr 1
      cases o with
      | none => simp [e, φ]
      | some k => simp [e]
  intro P Q hPQ
  rw [ev, ev] at hPQ
  exact e.injective (MvPolynomial.map_injective φ hφ (h hPQ))

/-- The same for power series: `y` a family of series over `C` whose images in the common field are
independent over `Ω`. -/
theorem joint_germ_ne_zero {𝕜 : Type} [Field 𝕜] {q : ℕ} (w : Setup 𝕜 q) {Key : Type}
    (y : Key → PowerSeries 𝕜) (h : Function.Injective (eval₂Hom (inc 𝕜) (fun k => ps 𝕜 (y k))))
    {n : ℕ} (e : Fin n → Key) (he : Function.Injective e) (Q : TestPoly 𝕜 n) (hQ : Q ≠ 0) :
    II105.germ (y ∘ e) Q ≠ 0 := by
  intro h0
  have hp : ∀ P : MvPolynomial (Option (Fin n)) 𝕜, ps 𝕜 (II105.germ (y ∘ e) P) =
      eval₂Hom ((inc 𝕜).comp w.world.c)
        (fun o : Option (Fin n) => o.elim (inc 𝕜 w.world.x) (fun i => ps 𝕜 (y (e i)))) P := by
    intro P
    unfold II105.germ
    induction P using MvPolynomial.induction_on with
    | C c =>
      rw [aeval_C, eval₂Hom_C]
      exact w.world.atC c
    | add P Q hP hQ => rw [map_add, map_add, map_add, hP, hQ]
    | mul_X P o hP =>
      rw [map_mul, map_mul, map_mul, hP, aeval_X, eval₂Hom_X']
      congr 1
      cases o with
      | none => exact w.world.atX
      | some i => rfl
  have h1 := joint_test w (fun i => ps 𝕜 (y (e i)))
    (inj_of_comp (inc 𝕜) e he _ _ (fun _ => rfl) h)
  exact hQ (h1 (by rw [map_zero, ← hp, h0, map_zero]))

section Actual
variable {K L : Type} [Field K] [CharZero K] [NormedField L]
    {l q m M J : ℕ} [hp : Fact l.Prime] [NormedAlgebra ℚ_[l] L]
    {j : K →+* L} {I : Type} {G : I → Type} {N : I → Set (K × K)}
    {t : Data l q I G} {u : Fin m → Index q G N}
variable {T : Tags N G} {d : Pair l j T J} {𝕜 : Type} [Field 𝕜] [Algebra (ZMod l) 𝕜]

/-- The reduced power series over `C` of the joint tuple: the reduced Witt coordinates of the
variable rectangle (`II150.reduced`) and of the series `W_{[i]}(x^m)` at the constant sites. -/
def jointSeries (g : Grid t j u M J) (𝕜 : Type) [Field 𝕜] [Algebra (ZMod l) 𝕜] {r' : ℕ} (hq : 2 ≤ q)
    (Es : Fin r' → ConstEq l q) :
    Fin g.columns.dim ⊕ CKey (CSite l q) r' → PowerSeries 𝕜 :=
  Sum.elim (II150.reduced 𝕜 g.columns) (fun k => PowerSeries.map (resC j 𝕜)
    ((serLift j (PowerSeries.expand k.1.1.val k.1.1.2.1 (Ser j hq Es k.1.2))).coeff k.2))

variable (g : Grid t j u M J) (a : Model t d) (gp : g.par = a.par)
    (r : LocalRows 𝕜 g.columns.dim) (rep : Represents g a gp r)
variable [CharP 𝕜 l] [IsAlgClosed 𝕜] [Algebra.IsAlgebraic (ZMod l) 𝕜]
variable (w : Setup 𝕜 q) {r' : ℕ} (hq : 2 ≤ q) (Es : Fin r' → ConstEq l q)

include rep in
/-- A nonzero polynomial over `C` in `x` and finitely many reduced joint series is nonzero. -/
theorem joint_spread (loc : Local21 t w.world) (cop : Nat.Coprime q l) (co : Coherent w.a.pos a)
    {n : ℕ} (e : Fin n → Fin g.columns.dim ⊕ CKey (CSite l q) r') (he : Function.Injective e)
    (Q : TestPoly 𝕜 n) (hQ : Q ≠ 0) : II105.germ (jointSeries g 𝕜 hq Es ∘ e) Q ≠ 0 := by
  refine joint_germ_ne_zero w (jointSeries g 𝕜 hq Es) ?_ e he Q hQ
  have H := joint_actual_generic g a gp r rep w hq Es loc cop co
  have hs : (fun k => ps 𝕜 (jointSeries g 𝕜 hq Es k)) = Sum.elim (point g.columns w.world)
      (fun k : CKey (CSite l q) r' => (constTuple j hq Es w k.1).coeff k.2) := by
    funext k
    rcases k with k | k
    · rfl
    · exact (wittRed_coeff j w _ _).symm
  rw [hs]
  exact H

include rep in
/-- **The multiplicity estimate for the reduced joint series.** If finitely many reduced joint series
satisfy a finite system (`II108.FiniteSystem`) of size `Δ`, every nonzero polynomial over `C` of
total degree at most `D` in `x` and these series has order at most `explicitBound q n D Δ`. -/
theorem joint_reduced_contact (loc : Local21 t w.world) (cop : Nat.Coprime q l)
    (co : Coherent w.a.pos a) {n D Δ : ℕ}
    (e : Fin n → Fin g.columns.dim ⊕ CKey (CSite l q) r') (he : Function.Injective e)
    (den : Polynomial 𝕜) (num : Fin n → TestPoly 𝕜 n)
    (sys : II108.FiniteSystem q n Δ (jointSeries g 𝕜 hq Es ∘ e) den num)
    (hn : 0 < n) (hD : 2 ≤ D) (hΔ : 2 ≤ Δ) (Q : TestPoly 𝕜 n) (hQ : Q ≠ 0)
    (deg : Q.totalDegree ≤ D) :
    ∃ v ≤ II150.explicitBound q n D Δ,
      PowerSeries.coeff v (II105.germ (jointSeries g 𝕜 hq Es ∘ e) Q) ≠ 0 := by
  have unitq : (q : 𝕜) ≠ 0 := by
    intro h
    have h1 := (CharP.cast_eq_zero_iff 𝕜 l q).mp h
    exact hp.out.one_lt.ne' (Nat.dvd_one.mp (cop ▸ Nat.dvd_gcd h1 dvd_rfl))
  exact II204.provider q n D Δ _ den num hq unitq hn hD hΔ
    (joint_spread g a gp r rep w hq Es loc cop co e he) sys Q hQ deg

end Actual

end CandidateII.Mixed
