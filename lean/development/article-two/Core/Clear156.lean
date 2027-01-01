import Core.Common156
import Core.Factors156
import Core.Budget156
noncomputable section
namespace II156
open II105 II150 MvPolynomial
variable {k Ω E : Type} [Field k] [Field Ω] [Field E] {n q : ℕ}

structure LocalRows (k : Type) [Field k] (n : ℕ) where
  d : Fin n → Polynomial k
  p : Fin n → TestPoly k n
  good : ∀ i, (d i).coeff 0 ≠ 0

namespace LocalRows
variable (r : LocalRows k n)
def sys (b : ℕ) : MapData k n := ⟨(n+1)*b+2,den r.d,num r.d r.p⟩
def coords (i : Fin n) :=
  C ((algebraMap (Polynomial k) (RatFunc k) (r.d i))⁻¹) * rationalize (r.p i)
def value (w : World k Ω E) (z : Fin n → Ω) (i : Fin n) :=
  eval₂Hom w.c (fun u => u.elim w.x z) (r.p i) / (r.d i).eval₂ w.c w.x
theorem nonzero (i : Fin n) : r.d i ≠ 0 := by
  intro e
  exact r.good i (by rw [e,Polynomial.coeff_zero])
theorem nz (i : Fin n) : rest r.d i ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun j _ => r.nonzero j

theorem same (b : ℕ) (w : World k Ω E) (z : Fin n → Ω) :
    phi w (r.sys b) z = r.value w z := by
  funext i
  have ne : (rest r.d i).eval₂ w.c w.x ≠ 0 := fun h => r.nz i (w.transcendental _ h)
  simp only [phi,sys,num,embed,map_mul,eval_factor,den_eq r.d i,Polynomial.eval₂_mul,value]
  exact mul_div_mul_left _ _ ne

theorem rat (i : Fin n) :
    C ((algebraMap (Polynomial k) (RatFunc k) (den r.d))⁻¹) *
      rationalize (num r.d r.p i) = r.coords i := by
  let f := algebraMap (Polynomial k) (RatFunc k)
  have ne : f (rest r.d i) ≠ 0 :=
    (map_ne_zero_iff f (IsFractionRing.injective _ _)).mpr (r.nz i)
  simp only [num,embed,map_mul,rationalize_factor,den_eq r.d i,mul_inv,coords]
  rw [← mul_assoc,← map_mul,← map_mul]
  congr 2
  rw [mul_right_comm,inv_mul_cancel₀ ne,one_mul]

theorem finite (b : ℕ) (y : Fin n → PowerSeries k) (hq : q ≠ 0)
    (bound : ∀ i, (r.d i).natDegree ≤ b ∧ (r.p i).totalDegree ≤ b)
    (eq : ∀ i, algebraMap (Polynomial k) _ (r.d i) * y i =
      germ (fun j => PowerSeries.expand q hq (y j)) (r.p i))
    (fin : (aeval (R:=RatFunc k) r.coords).toRingHom.Finite) :
    II108.FiniteSystem q n (r.sys b).Δ y (r.sys b).den (r.sys b).num := by
  obtain ⟨h,a,c,e⟩ := common r.d r.p b fun i => ⟨r.good i,bound i⟩
  refine ⟨hq,h,a,c,fun i => ⟨e i,?_⟩,?_⟩
  · have g := germ_factor (fun j => PowerSeries.expand q hq (y j)) (rest r.d i)
    unfold germ at *
    simp only [sys,num,embed,den_eq r.d i,map_mul,g,mul_assoc,eq]
  · simp only [II108.finiteEndomorphism,sys,r.rat]
    exact fin
