import Core.Chain166
import Core.Extension166
namespace II166
open MvPolynomial

theorem proj {Ω : Type} [Field Ω] [IsAlgClosed Ω] {l : ℕ} [Fact l.Prime] [CharP Ω l]
    (σ : Ω ≃+* Ω) (A B : ℕ → ℕ → Ω) (n : ℕ)
    (T : ∀ i k, i < k → A i k = 0 ∧ B i k = 0)
    (ha : A n n ≠ 0) (hb : B n n = 0)
    (prev : KDense (fun x : Fin n → Ω => chain l A B n (σ ∘ x))) :
    ∀ P : MvPolynomial {i : Fin (n+1) // i ≠ Fin.last n} Ω,
    (∀ x ∈ {y : Fin (n+1) → Ω | ∃ k : ℕ, 0<k ∧
      (fun z => chain l A B (n+1) (σ ∘ z))^[k] y = 0},
      MvPolynomial.eval (fun i => x i.val) P = 0) → P = 0 := by
  let F (z : Fin (n+1) → Ω) := chain l A B (n+1) (σ ∘ z)
  let f (z : Fin n → Ω) := chain l A B n (σ ∘ z)
  let p (z : Fin (n+1) → Ω) (i : Fin n) := z i.castSucc
  have lift (x y) (e : f y = p x) : ∃ z, p z = y ∧ F z = x := by
    let a := ∑ k : Fin n, (A n k * σ (y k) + B n k * σ (y k) ^ l)
    let w := σ.symm ((x (Fin.last n) - a) / A n n)
    let z : Fin (n+1) → Ω := Fin.snoc y w
    refine ⟨z,by funext i; simp [z,p],?_⟩
    funext i
    unfold F chain
    rw [Fin.sum_univ_castSucc]
    cases i using Fin.lastCases with
    | last =>
      simp only [Fin.val_last,Function.comp_apply,z,Fin.snoc_castSucc,Fin.snoc_last,
        Fin.val_castSucc,hb,zero_mul,add_zero,w,RingEquiv.apply_symm_apply,mul_div_cancel₀ _ ha]
      exact add_sub_cancel _ _
    | cast i =>
      have h := T i.val n i.isLt
      simp only [Fin.val_last,Function.comp_apply,z,Fin.snoc_castSucc,Fin.snoc_last,
        Fin.val_castSucc,h.1,h.2,zero_mul,add_zero]
      exact congrFun e i
  let D := {i : Fin (n+1) // i ≠ Fin.last n}
  let idx (i : D) : Fin n := ⟨i.val.val,by
    have h := i.property
    have ne : i.val.val ≠ n := fun e => h (Fin.ext e)
    have := i.val.isLt
    omega⟩
  let Q (x : Fin n → Ω) (i : D) := x (idx i)
  intro P van
  apply MvPolynomial.funext
  intro u
  rw [map_zero]
  let r : Fin n → Ω := fun i => u ⟨i.castSucc,Fin.castSucc_ne_last i⟩
  have eq : Q r = u := by funext i; rfl
  rw [← eq]
  apply prev.pull Q (fun i => ⟨X (idx i),fun x => by simp [Q]⟩) P _ r
  rintro y ⟨k,hk,h⟩
  obtain ⟨z,hz,hkz⟩ := II164.liftKernel F f p rfl lift k y h
  rw [← hz]
  exact van z ⟨k,hk,hkz⟩

end II166
