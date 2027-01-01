import Core.Examples177
noncomputable section
namespace II177
open II106 II175 Polynomial A152
variable {K L : Type} [Field K] [CharZero K] [NormedField L]
    {l q : ℕ} [hp : Fact l.Prime]
    {I : Type} {G : I → Type} {C : Type} [Field C] [IsAlgClosed C] [CharP C l]

def nodes (x : K × K) (_ : I) : Set (K × K) := {x}
abbrev Label (q : ℕ) (G : I → Type) := Σ i, G i × {n : ℕ // 0 < n ∧ Nat.Coprime n q} × ℕ
def coord (x : K × K) (z : Label q G) : Index q G (nodes x) :=
  ⟨⟨⟨z.1,⟨x,rfl⟩⟩,z.2.1,z.2.2.1.val,z.2.2.2,0,0⟩,z.2.2.1.property⟩

theorem coordInj (x : K × K) : Function.Injective (coord (q := q) (G := G) x) := by
  rintro ⟨i,g,⟨n,h⟩,j⟩ ⟨i',g',⟨n',h'⟩,j'⟩ e
  have eq := congrArg (fun z : Index q G (nodes x) => z.val.1.1) e
  change i = i' at eq
  subst i'
  simp [coord] at e
  simp [e]

theorem longPivot (t : Data l q I G) (x : K × K) (α : K) (hq : 2 ≤ q)
    (more : ∀ i, t.more i = ∅)
    (long : ∀ i, ∀ n : ℕ, 0 < n → (weight t i x l).eval (α^n) ≠ 0) :
    ∀ b, pivot t (nodes x) α 0 b := by
  rintro ⟨i,⟨y,hy⟩⟩ a
  change y = x at hy
  subst y
  refine ⟨l,⟨by simp [alphabet],?_,fun n => Real.log n,?_,?_⟩,?_⟩
  · intro e
    apply long i 1 one_pos
    change weight t i x l = 0 at e
    simp [e]
  · intro a b ha hb
    dsimp only
    rw [Nat.cast_mul,Real.log_mul (by positivity) (by positivity)]
  · intro e he _ ne
    simp [alphabet,more,ne] at he
    subst e
    apply Real.log_lt_log (by simp)
    exact_mod_cast hp.out.one_lt
  · intro n hn _
    exact long i _ (Nat.mul_pos (pow_pos (by omega) _) hn)

variable [NormedAlgebra ℚ_[l] L] [Algebra (ZMod l) C] [Algebra.IsAlgebraic (ZMod l) C]
variable [Algebra.IsAlgebraic ℚ K] [IsAlgClosed K] [IsAlgClosure ℚ_[l] L]
variable [Algebra K ℂ] [∀ i, Nonempty (G i)]
def value (α : K) (f : PowerSeries K) (n j : ℕ) :=
  ∑' a : ℕ, algebraMap K ℂ (PowerSeries.coeff a (II105.theta^[j] f)) * (algebraMap K ℂ α)^(n*a)
theorem specialize (t : Data l q I G) (x : K × K)
    (j : K →+* L) (α : K) (hK : ∀ t, KollarStatement C (Option (Fin t)))
    (hU : ∀ t, HilbertUpperStatement C (Option (Fin t)))
    (hL : ∀ t, HilbertLowerStatement C (Option (Fin t)))
    (hq : 2 ≤ q) (cop : Nat.Coprime q l) (e : Easy C t)
    (ha : 0 < ‖algebraMap K ℂ α‖) (hz : ‖algebraMap K ℂ α‖ < 1)
    (hx : ‖j x.1‖ = 1 ∧ ‖j x.2‖ < 1)
    (more : ∀ i, t.more i = ∅)
    (long : ∀ i, ∀ n : ℕ, 0 < n → (weight t i x l).eval (α^n) ≠ 0)
    (F : ∀ i, G i → Germ K) (sol : ∀ i g, solves t i x g (F i g)) :
    AlgebraicIndependent K (fun z : Label q G =>
      value α (II105.hassePair 0 0 (F z.1 z.2.1)) z.2.2.1.val z.2.2.2) := by
  have H := (cor29 t (nodes x) j α hK hU hL hq cop e ha hz
    (by rintro i y (rfl : y = x);exact hx)
    (fun b => F b.1) (by rintro ⟨i,⟨y,h⟩⟩ g;change y = x at h;subst y;exact sol i g)).1
    (longPivot t x α hq more long)
  simpa only [Function.comp_def,valAt,coord,pow_zero,one_mul,value] using
    H.comp (coord x) (coordInj x)
end II177
