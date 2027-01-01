import Core.Diagonal166
noncomputable section
namespace II166
open II105 II106 II108 II150 II151 II153 II155 II156 II161 Finset MvPolynomial
open scoped Classical
variable {K L : Type} [Field K] [CharZero K] [NormedField L]
    {l q m M J v w : ℕ} [hp : Fact l.Prime] [NormedAlgebra ℚ_[l] L]
    {j : K →+* L} {I : Type} {G : I → Type} {N : I → Set (K × K)}
    {t : Data l q I G} {u : Fin m → Index q G N}


open II164 II154 II159 II162
variable {R : Subring K}

open II157 II119

variable {T : Tags N G} {d : Pair l j T J} {C : Type} [Field C] [Algebra (ZMod l) C]
    {s : Columns l j G} {i : Fin s.count}

variable (g : Grid t j u M J) (a : Model t d) (gp : g.par = a.par)
    (r : LocalRows C g.columns.dim) (rep : Represents g a gp r)
    (w : Setup C q) [CharP C l]

theorem partCoeff {A : Type} [CommRing A] (p : Polynomial A) (n k : ℕ) :
    (part n p).coeff k = (k.choose n : A) * p.coeff k := by
  have E := congrArg (PowerSeries.coeff k) (part_spec n p).2.symm
  simpa [coeff_diff] using E

theorem partMap {A B : Type} [CommRing A] [CommRing B]
    (f : A →+* B) (p : Polynomial A) (n : ℕ) :
    (part n p).map f = part n (p.map f) := by
  ext k
  simp [Polynomial.coeff_map,partCoeff]

theorem partSmul {A : Type} [CommRing A] (p : Polynomial A) (n : ℕ) (u : A) :
    part n (Polynomial.C u * p) = Polynomial.C u * part n p := by
  ext k
  simp only [partCoeff,Polynomial.coeff_C_mul]
  ring

theorem partZero {A : Type} [CommRing A] (n : ℕ) :
    part n (0 : Polynomial A) = 0 := by
  ext k
  simp [partCoeff]

theorem partStart {A : Type} [CommRing A] (p : Polynomial A) :
    part 0 p = p := by
  ext k
  simp [partCoeff]

theorem partSlope {A : Type} [CommRing A] (p : Polynomial A) :
    part 1 p = Polynomial.X * p.derivative := by
  ext k
  cases k with
  | zero => simp [partCoeff]
  | succ k => simp [partCoeff,Polynomial.coeff_derivative,mul_comm]

def atOrder (w : Setup C q) (m : ℕ) (p : Polynomial ℚ) (n : ℕ) :=
  (part n (red C p)).eval₂ w.world.c (w.world.x^m)

omit [CharP C l] in
theorem sitePart (p : Polynomial (base l j)) (m n : ℕ) :
    II155.i C (atSite C l j m (part n p)) =
    (part n (p.map (redCoeffs l j C))).eval₂ w.world.c (w.world.x^m) := by
  rw [atSite,partMap,Polynomial.hom_eval₂,map_pow]
  rfl
end II166
