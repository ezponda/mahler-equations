import ArticleOne.I4ContactoPair
open ArticleI MvPolynomial Finset Real
open scoped Classical
namespace I4Contacto
noncomputable section
variable {I : Type} {E : List ℤ} {N d : ℕ}

def Cells.image (s : Cells I E N d) (Q α : K) (v : I → K) :
    (Fin N → ℤ) →+ MvPolynomial I K where
  toFun c := C Q * bind₁ (specialInputs α v) (s.poly c)
  map_zero' := by simp [Cells.poly,candidateTerm]
  map_add' := by
    intro a b
    simp [Cells.poly,candidateTerm,add_mul,sum_add_distrib,mul_add]

structure Prices (H G N m a b : ℕ) (ρ : ℝ) where
  e : ℕ
  D : ℕ
  F : ℕ
  dim : m = e*F
  pos : 0 < D
  c : ℝ
  cost : ℝ
  h : ℝ
  ε : ℝ
  density : c*H*D ≤ (G:ℝ)*N
  margin : e*(cost+2)*(1-(F:ℝ)/D)+e*ε+e*h/H < ρ*c
  small : ρ*G ≤ log (a+1 : ℝ)
  large : (cost+2)*H ≤ log (b+1 : ℝ)
  width : ℕ
  pw : 0 < width
  height : log width ≤ (cost+2)*H+h+ε*H

abbrev Boxes (N m a b : ℕ) := (Fin N → Fin (a+1)) × (Fin m → Fin (b+1))
def diffImage {m a b : ℕ} (ψ : (Fin N → ℤ) →+ MvPolynomial I K)
    (R : MvPolynomial I K) (V : (Fin m → Fin (b+1)) → MvPolynomial I K)
    (z : Boxes N m a b) := ψ (boxVec N a z.1) - R * V z.2

theorem pricedPair {H G m a b : ℕ} {ρ : ℝ} (p : Prices H G N m a b ρ)
    (ph : 0 < H) (pr : 0 ≤ ρ)
    (s : Cells I E N d) (Q α : K) (v : I → K)
    (R : MvPolynomial I K) (nz : R ≠ 0)
    (V : (Fin m → Fin (b+1)) → MvPolynomial I K) (inj : Function.Injective V)
    (code : Boxes N m a b → Fin (p.e*p.D) → Fin p.width)
    (sep : ∀ i j, code i = code j →
      diffImage (s.image Q α v) R V i = diffImage (s.image Q α v) R V j) :
    ∃ c : Fin N → ℤ, c ≠ 0 ∧ (∀ i, |c i| ≤ (a:ℤ)) ∧ ∃ y z,
      C Q * bind₁ (specialInputs α v) (s.poly c) = R*(V y-V z) := by
  let f : Boxes N m a b → MvPolynomial I K := diffImage (s.image Q α v) R V
  have bound : (univ.image f).card ≤ p.width^(p.e*p.D) := by
    have rep (y : ↥(univ.image f)) : ∃ i, f i = y.val := by
      obtain ⟨i,_,h⟩ := mem_image.mp y.property
      exact ⟨i,h⟩
    choose j hj using rep
    have hi : Function.Injective (code ∘ j) := by
      intro y z h
      exact Subtype.ext ((hj y).symm.trans ((sep _ _ h).trans (hj z)))
    simpa [Fintype.card_fun] using Fintype.card_le_of_injective _ hi
  have w := p.pw
  have pos : 0 < (univ.image f).card := card_pos.mpr (univ_nonempty.image f)
  have size := log_le_log (by exact_mod_cast pos : (0:ℝ)<(univ.image f).card)
    (by exact_mod_cast bound : ((univ.image f).card:ℝ) ≤ (p.width:ℝ)^(p.e*p.D))
  rw [log_pow,Nat.cast_mul] at size
  have big := budgetGap (by exact_mod_cast ph : (0:ℝ)<H) pr
    (by exact_mod_cast p.pos : (0:ℝ)<p.D) p.margin p.density
  rw [← Nat.cast_mul p.e p.F,← p.dim] at big
  exact shortPair R nz (s.image Q α v) V inj p.small p.large big
    (size.trans (mul_le_mul_of_nonneg_left p.height (by positivity)))
