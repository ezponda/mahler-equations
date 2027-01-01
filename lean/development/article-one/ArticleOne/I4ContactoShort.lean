import ArticleOne.I4ContactoAverage
import ArticleOne.I4ContactoReduced
open Real Finset
open scoped Classical
namespace I4Contacto
noncomputable section

def boxVec (N n : ℕ) (v : Fin N → Fin (n+1)) : Fin N → ℤ := fun i => (v i).val

theorem shortMultiple {T : Type*} [CommRing T] [IsDomain T]
    {N m a b : ℕ} (R : T) (nz : R ≠ 0) (ψ : (Fin N → ℤ) →+ T)
    (V : (Fin m → Fin (b+1)) → T) (inj : Function.Injective V)
    {A B C : ℝ} (la : A ≤ log (a+1 : ℝ)) (lb : B ≤ log (b+1 : ℝ))
    (big : C < N*A + m*B)
    (small : log ((univ.image (fun z : (Fin N → Fin (a+1)) × (Fin m → Fin (b+1)) =>
      ψ (boxVec N a z.1) - R * V z.2)).card : ℝ) ≤ C) :
    ∃ v : Fin N → ℤ, v ≠ 0 ∧ (∀ i, |v i| ≤ (a : ℤ)) ∧ R ∣ ψ v := by
  let f := fun z : (Fin N → Fin (a+1)) × (Fin m → Fin (b+1)) =>
    ψ (boxVec N a z.1) - R * V z.2
  have coll : ¬ Function.Injective f := by
    intro hi
    change log ((univ.image f).card : ℝ) ≤ C at small
    rw [card_image_of_injective _ hi,card_univ,Fintype.card_prod,Fintype.card_fun,
      Fintype.card_fun] at small
    simp only [Fintype.card_fin,Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_one] at small
    rw [log_mul (by positivity) (by positivity),log_pow,log_pow] at small
    exact big.not_ge ((add_le_add (mul_le_mul_of_nonneg_left la (Nat.cast_nonneg N))
      (mul_le_mul_of_nonneg_left lb (Nat.cast_nonneg m))).trans small)
  unfold Function.Injective at coll
  push Not at coll
  obtain ⟨⟨x,y⟩,⟨u,v⟩,eq,ne⟩ := coll
  change ψ (boxVec N a x) - R*V y = ψ (boxVec N a u) - R*V v at eq
  refine ⟨boxVec N a x - boxVec N a u,?_,?_,V y-V v,?_⟩
  · intro h
    have e := sub_eq_zero.mp h
    rw [e] at eq
    have ey := inj (mul_left_cancel₀ nz (sub_right_injective eq))
    have ex : x = u := by
      funext i
      apply Fin.ext
      exact_mod_cast (show ((x i).val : ℤ) = (u i).val from congrFun e i)
    exact ne (by rw [ex,ey])
  · intro i
    change |((x i).val : ℤ) - (u i).val| ≤ (a : ℤ)
    exact abs_le.mpr (by omega)
  · rw [map_sub,mul_sub]
    linear_combination eq
