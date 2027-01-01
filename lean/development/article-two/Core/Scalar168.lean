import Core.Depend168
import Core.Pad168
import Core.First168
noncomputable section
namespace II168
open MvPolynomial
variable {J Ω E : Type} [Field Ω] [Field E] {n l : ℕ}

def lines (l : ℕ) (A B D : J → Ω) (n : ℕ) (x : J × Fin n → Ω) (i : J × Fin n) :=
  A i.1 * x i + B i.1 * (x i)^l +
    if h : 0 < i.2.val then D i.1 * x (i.1,⟨i.2.val-1,by omega⟩) else 0

def mixed (ι : Ω →+* E) (l : ℕ) (A B D : J → Ω) (n : ℕ) :=
  lines l (ι ∘ A) (ι ∘ B) (ι ∘ D) n
end II168
