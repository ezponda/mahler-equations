import Core.Return161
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

def act {R : Type} [Field R] (f : RatFunc C →+* R) {n : ℕ} (r : LocalRows C n)
    (y : Fin n → R) (k : Fin n) :=
  eval₂Hom f y (r.coords k)

def coeffLift (l : ℕ) [Fact l.Prime] [NormedAlgebra ℚ_[l] L] (j : K →+* L)
    (C : Type) [Field C] [Algebra (ZMod l) C] :=
  (WittVector.map (ps C)).comp (redLift l j C)
theorem realized (row : Row l j s i) (n : ℕ) (D : Polynomial C) (P : TestPoly C s.dim)
    (hD : D.coeff 0 ≠ 0) (h : Presents C row n D P) (y : Fin s.dim → E C) :
    eval₂Hom (II155.rf C) y (MvPolynomial.C ((algebraMap (Polynomial C) (RatFunc C) D)⁻¹) *
      II105.rationalize P) = (row.run (coeffLift l j C) y).coeff n := by
  have H := congrArg (eval y) (bridge row n D P hD h MvPolynomial.X)
  rw [map_eval₂Hom,← WittVector.map_coeff,natural] at H
  have e : (eval y).comp (MvPolynomial.C.comp (II155.rf C)) = II155.rf C := by ext a; simp
  have E' : eval y ∘ MvPolynomial.X = y := by funext a; simp
  have G : (WittVector.map (eval y)).comp
      ((WittVector.map (MvPolynomial.C.comp (ps C))).comp (redLift l j C)) =
      coeffLift l j C := by
    apply RingHom.ext
    intro w
    ext k
    simp [coeffLift,WittVector.map_coeff]
  rw [e,E',G] at H
  simpa only [eval_X] using H

variable {A : Type} [CommRing A]
omit [CharZero K] in
theorem truncPlus (x y : Fin s.dim → A) (b : Fin s.count) (k : ℕ) (h : k < s.len b) :
    (vec s (plus s x y) b).coeff k = (vec s x b + vec s y b).coeff k := by
  have E := congrArg (TruncatedWittVector.coeff ⟨k,h⟩)
    (truncCoords s (vec s x + vec s y) b)
  rw [WittVector.coeff_truncate,WittVector.coeff_truncate] at E
  exact E

def enough (r : Row l j s i) := ∀ e : r.A, s.len i ≤ s.len (r.wire e) +
    if r.branch e = 1 ∨ r.branch e = l then 0 else 1
theorem ready (g : Grid t j u M J) (a : Model t d) (gp : g.par = a.par)
    (hq : 2 ≤ q) (i : Fin g.columns.count) : enough (circuit g a gp i) := by
  intro e
  change Inputs d g i at e
  by_contra! h
  exact (lt_irrefl _ (connected g a gp i hq e _ h).1)

omit [CharZero K] in
theorem runPlus [CharP A l] (r : Row l j s i) (hr : enough r)
    (f : PowerSeries (base l j) →+* WittVector l A) (x y : Fin s.dim → A) :
    WittVector.truncate (s.len i) (r.run f (plus s x y)) +
      WittVector.truncate (s.len i) (r.run f 0) =
    WittVector.truncate (s.len i) (r.run f x) +
      WittVector.truncate (s.len i) (r.run f y) := by
  simp only [Row.run,map_add,map_sum]
  rw [add_add_add_comm,add_add_add_comm (WittVector.truncate _ (f _)) _ (WittVector.truncate _ (f _))]
  congr 1
  rw [← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro e _
  have E := cut (s.len i) (r.branch e) (vec s (plus s x y) (r.wire e))
    (vec s x (r.wire e) + vec s y (r.wire e)) (by
      intro k hk
      have := hr e
      exact truncPlus x y _ k (by omega))
  have Z : vec s (0 : Fin s.dim → A) (r.wire e) = 0 := by
    ext k
    simp [vec]
  rw [E,Z]
  split <;> simp [map_add,mul_add]
