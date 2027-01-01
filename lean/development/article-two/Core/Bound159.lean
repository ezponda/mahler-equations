import Core.Circuit159
import Core.Eval159
import Core.Degree159
import Core.Dilation159
noncomputable section
namespace II159
open II105 II106 II107 II108 II150 II151 II153 Finset PowerSeries
open scoped Classical
variable {K L : Type} [Field K] [CharZero K] [NormedField L]
    {l q m M J v w : ℕ} [hp : Fact l.Prime] [NormedAlgebra ℚ_[l] L]
    {j : K →+* L} {I : Type} {G : I → Type} {N : I → Set (K × K)}
    {t : Data l q I G} {u : Fin m → Index q G N}


open II122
variable {R : Subring K}

open II157 II119

attribute [local instance] II118.psZero
variable {s : Columns l j G} {i : Fin s.count} {B : ℕ}

abbrev Amb (R : Type) [CommRing R] (n : ℕ) := MvPolynomial (Fin n) (PowerSeries R)
def universal (l : ℕ) [Fact l.Prime] [NormedAlgebra ℚ_[l] L] (j : K →+* L) (n : ℕ) :
    PowerSeries (base l j) →+* WittVector l (Amb (base l j) n) :=
  (WittVector.map MvPolynomial.C).comp
    (II118.lift l (II118.expandRing _ l (Fact.out : l.Prime).ne_zero)
      (II118.seriesLift l (residue l j) (fun u => (ker l j u).mp) ZMod.pow_card))
def Row.univ (r : Row l j s i) := r.run (universal l j s.dim) MvPolynomial.X

theorem ghostU (f : PowerSeries (base l j)) (k n : ℕ) :
    WittVector.ghostComponent k (universal l j n f) =
     MvPolynomial.C (expand (l^k) (pow_ne_zero _ hp.out.ne_zero) f) := by
  rw [universal,RingHom.comp_apply,II118.mapGhost,
    II118.seriesGhost l (residue l j) (fun u => (ker l j u).mp) ZMod.pow_card]

def room (l B m n : ℕ) := (n+1)*(B*(l^n*m)) + l^n

theorem room_le (l B m n : ℕ) :
    room l B m n * l^n ≤ II156.cap l B m n := by
  unfold room II156.cap
  rw [two_mul,pow_add]
  apply Nat.le.intro (k:=((B+1)*1*(n+1)+m*(n+1)-1)*(l^n*l^n))
  have e : (B+1)*1*(n+1)+m*(n+1)-1 = B*n+B+n+m*(n+1) := by
    rw [show (B+1)*1*(n+1)+m*(n+1) = B*n+B+n+m*(n+1)+1 by ring]
    omega
  rw [e]
  ring

omit [CharZero K] in
theorem tr (n : ℕ) (p : Polynomial (base l j)) :
    MvPolynomial.map (PowerSeries.map (base l j).subtype)
      (MvPolynomial.C (p : PowerSeries (base l j)) : Amb (base l j) n) =
    MvPolynomial.C ((p.map (base l j).subtype : Polynomial K) : PowerSeries K) := by
  rw [MvPolynomial.map_C]
  congr 1
  ext
  simp [PowerSeries.coeff_map]
