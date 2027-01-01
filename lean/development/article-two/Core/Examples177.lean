import Core.Return175
import Core.Solution
noncomputable section
namespace II177
open II106 Polynomial
def liftInt (P : ℤ[X]) := P.map (Int.castRingHom ℚ)

theorem integral (l : ℕ) (P : ℤ[X]) : good l (liftInt P) := by
  intro n
  simp [liftInt,coeff_map]

theorem reduce (k : Type) [Field k] (P : ℤ[X]) :
    red k (liftInt P) = P.map (Int.castRingHom k) := by
  ext n
  rw [red,finset_sum_coeff,Finset.sum_eq_single n]
  · simp [coeff_monomial,liftInt,coeff_map]
  · intro j _ h
    simp [coeff_monomial,h,Ne.symm h]
  · intro h
    simp [notMem_support_iff] at h
    simp [h]

def exampleData (l q : ℕ) {I : Type} {G : I → Type} (A B D : I → ℤ[X])
    (b : ∀ i, G i → ℕ) (pos : ∀ i g, 0 < b i g) : Data l q I G where
  A i := liftInt (A i)
  B i := liftInt (B i)
  D i := liftInt (D i)
  more _ := ∅
  P _ _ := 0
  p _ _ := X
  a _ _ := 1
  b := b
  ok i := by
    refine ⟨integral _ _,integral _ _,integral _ _,by simp,fun g => ?_⟩
    have h := integral l X
    exact ⟨by simpa [liftInt] using h,by simp,one_pos,pos i g⟩

theorem redX (k : Type) [Field k] : red k X = X := by
  simpa [liftInt] using reduce k X

abbrev Sites := {c : ℕ // 0 < c ∧ Nat.Coprime c 6}
abbrev Exponents := {e : ℕ // 0 < e}
def universal (l q : ℕ) : Data l q Unit (fun _ => Unit) :=
  exampleData l q (fun _ => 1-X) (fun _ => 1) (fun _ => 1) (fun _ _ => 1) (by simp)

def sigmaP (c : ℕ) := ∑ j ∈ Finset.range c, (X:ℤ[X])^j
def many : Data 3 2 Sites (fun _ => Exponents) :=
  exampleData 3 2 (fun c => (1-X)*(sigmaP c)^2) (fun c => 1+X^(c:ℕ))
    (fun c => X*(sigmaP c)^2) (fun _ e => e.val) (fun _ e => e.property)
end II177
