import Core.FreeTower175
import Core.Order175
noncomputable section
namespace II175
open II106 II174 Polynomial
variable {K : Type} [Field K] {q l : ℕ}

private theorem natOrd (m : ℕ) (x : Kˣ) : ord (m:RatFunc K) x = 0 := by
  have E := ordRF (Polynomial.C (m:K)) x
  rw [rootMultiplicity_C] at E
  simpa [rf] using E

private theorem scaleOrd (m : ℕ) (n : (m:K) ≠ 0) (f : RatFunc K) (x : Kˣ) :
    ord ((m:RatFunc K)*f) x = ord f x := by
  have nz : (m : RatFunc K) ≠ 0 := by
    simpa using (_root_.map_ne_zero (algebraMap K (RatFunc K))).mpr n
  by_cases z : f = 0
  · rw [z,mul_zero]
  rw [ord_mul _ _ nz z,natOrd,zero_add]

private theorem noSolve [IsAlgClosed K] (hq : 2 ≤ q) (qn : (q:K) ≠ 0)
    (A P : Polynomial K) (an : A ≠ 0) (pn : P ≠ 0)
    (x : Kˣ) (free : Free q A x) (lt : P.rootMultiplicity (x:K) < A.rootMultiplicity (x:K))
    (m n : ℕ) (mn : (m:K) ≠ 0) (f : RatFunc K)
    (e : (m:RatFunc K)*sig q f - f = rf P / rf A + (n:RatFunc K)) : False := by
  have E (z : Kˣ) : ord (rf P / rf A) z =
      (P.rootMultiplicity (z:K) : ℚ) - A.rootMultiplicity (z:K) := ord_frac P A pn an z
  have H (z : Kˣ) : ord ((m:RatFunc K)*sig q f) z = ord f (z^q) := by
    rw [scaleOrd m mn,ordSig (by omega) qn]
  apply towerImpossible hq qn x free.1 f
  · by_contra! h
    have neg : ord (rf P / rf A) x < 0 := by
      rw [E,sub_neg]; exact_mod_cast lt
    have reg := regSub (a := (m:RatFunc K)*sig q f) (b := f) (x := x)
      (by rw [H]; exact le_of_not_gt h.2) (le_of_not_gt h.1)
    rw [e,domAdd neg (by rw [natOrd]; exact neg)] at reg
    exact neg.not_ge reg
  · intro y hy py
    have rr : 0 ≤ ord (rf P / rf A) y := by
      rw [E,rootMultiplicity_eq_zero (show ¬ A.IsRoot (y:K) from free.2.2 y hy)]
      simp
    have reg := regAdd rr (natOrd n y).ge
    rw [← e] at reg
    have neg : ord ((m:RatFunc K)*sig q f) y < 0 := by rw [H]; exact py
    by_contra h
    rw [domSub neg (lt_of_lt_of_le neg (le_of_not_gt h))] at reg
    exact neg.not_ge reg

private theorem derivNZ (A : Polynomial K) (an : A ≠ 0) (x : K) (root : A.IsRoot x)
    (unit : (A.rootMultiplicity x : K) ≠ 0) : derivative A ≠ 0 := by
  have pos := (rootMultiplicity_pos an).mpr root
  have d := derivative_rootMultiplicity_of_root_of_mem_nonZeroDivisors root
    (mem_nonZeroDivisors_iff_ne_zero.mpr unit)
  intro z
  rw [z,rootMultiplicity_zero] at d
  have e : A.rootMultiplicity x = 1 := by omega
  obtain ⟨g,hg,ng⟩ := A.exists_eq_pow_rootMultiplicity_mul_and_not_dvd an x
  rw [e,pow_one] at hg
  rw [hg,derivative_mul,derivative_X_sub_C,one_mul] at z
  have nz := congrArg (eval x) z
  simp at nz
  exact ng (dvd_iff_isRoot.mpr nz)

theorem h2 [IsAlgClosed K] [hp : Fact l.Prime] [CharP K l] (hq : 2 ≤ q)
    (cop : Nat.Coprime q l) (A B D : Polynomial K) (an : A ≠ 0) (dn : D ≠ 0)
    (h : H2 l q A D) :
    (¬ ∃ u v : RatFunc K, sig q u - u = rf D/rf A ∧
      sig q v - (rf A)^(l-1)*v = rf B/rf A*(u-(sig q u)^l)) ∧
    (∀ n : Fin l, ¬ ∃ f : RatFunc K, (q : RatFunc K) * sig q f - f =
      rf (X * derivative A) / rf A + (n.val : RatFunc K)) := by
  have cast (a : ℕ) (ha : Nat.Coprime a l) : (a:K) ≠ 0 := by
    rw [Ne,CharP.cast_eq_zero_iff K l]
    exact hp.out.coprime_iff_not_dvd.mp ha.symm
  have qn := cast q cop
  constructor
  · rintro ⟨u,v,e,-⟩
    obtain ⟨x,free,lt⟩ := h.2
    exact noSolve hq qn A D an dn x free lt 1 0 (by simp) u (by simpa using e)
  · rintro n ⟨f,e⟩
    obtain ⟨x,free,pc⟩ := h.1
    have un := cast _ pc
    have rt : A.IsRoot x := free.2.1
    have nz := mul_ne_zero (X_ne_zero (R:=K)) (derivNZ A an x rt un)
    refine noSolve hq qn A _ an nz x free ?_ q n.val qn f e
    rw [rootMultiplicity_mul nz,rootMultiplicity_eq_zero
      (show ¬ (X : Polynomial K).IsRoot x by simp [IsRoot]),zero_add,
      derivative_rootMultiplicity_of_root_of_mem_nonZeroDivisors rt
        (mem_nonZeroDivisors_iff_ne_zero.mpr un)]
    exact Nat.sub_lt ((rootMultiplicity_pos an).mpr rt) Nat.one_pos
end II175
