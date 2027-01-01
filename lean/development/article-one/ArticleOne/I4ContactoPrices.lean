import ArticleOne.I4ContactoWidth
open ArticleI Finset Real
open scoped Classical
namespace I4Contacto
noncomputable section

def priceRate (Z ρ : ℝ) := log Z + ρ
def priceU (ρ : ℝ) (M : ℕ) := ⌊exp (ρ*(M^2:ℕ))⌋₊
def priceB (Z ρ : ℝ) (H : ℕ) := ⌊exp ((priceRate Z ρ+2)*H)⌋₊

theorem makePrices {N e D F M H : ℕ} {Z ρ c h C W : ℝ}
    (pz : 1 ≤ Z) (pr : 0 ≤ ρ) (pm : 0 < M) (gh : M^2 < H) (ph : 0 ≤ h)
    (pc : 0 ≤ C) (pw : 0 ≤ W) (pd : 0 < D)
    (dense : c*H*D ≤ ((M^2:ℕ):ℝ)*N)
    (margin : (e:ℝ)*(priceRate Z ρ+2)*(1-(F:ℝ)/D)+e*(15*M/H)+e*h/H < ρ*c)
    (n : (N:ℝ) ≤ exp (6*M)) (m : ((e*F:ℕ):ℝ) ≤ exp M)
    (l : C ≤ exp M) (w : W ≤ exp M) :
    ∃ p : Prices H (M^2) N (e*F) (priceU ρ M) (priceB Z ρ H) ρ,
      p.e = e ∧ p.D = D ∧ p.F = F ∧
      2*(N*priceU ρ M*⌈C*Z^H⌉₊+e*F*priceB Z ρ H*⌈C*(exp h*W)⌉₊)+1 ≤ p.width := by
  let t := (priceRate Z ρ+2)*H
  let k := ρ*((M^2:ℕ):ℝ)
  have pl := log_nonneg pz
  have hp : (0:ℝ) < H := by exact_mod_cast (show 0 < H by omega)
  have pos : 0 ≤ priceRate Z ρ := add_nonneg pl pr
  have le : k ≤ ρ*H := mul_le_mul_of_nonneg_left (by exact_mod_cast gh.le) pr
  have z : (H:ℝ)*log Z ≤ t-k := by unfold t priceRate; linarith
  have sub : k ≤ t := by nlinarith
  have zz : Z^H ≤ exp (t-k) := by
    conv_lhs => rw [← exp_log (by linarith : 0 < Z),← exp_nat_mul]
    exact exp_le_exp.mpr z
  let width := 2*(N*priceU ρ M*⌈C*Z^H⌉₊+e*F*priceB Z ρ H*⌈C*(exp h*W)⌉₊)+1
  refine ⟨⟨e,D,F,rfl,pd,c,priceRate Z ρ,h,15*M/H,dense,margin,
    logFloor _,logFloor _,width,Nat.succ_pos _,?_⟩,rfl,rfl,rfl,le_rfl⟩
  rw [div_mul_cancel₀ _ hp.ne']
  exact widthBudget (by exact_mod_cast pm) ph pc pw (by positivity)
    (by positivity) n m l w (Nat.floor_le (exp_pos k).le) zz sub
    (Nat.floor_le (exp_pos t).le)
