import Core.Coset136
namespace II138
open MvPolynomial II129 II132 II127
variable {K I : Type} [Field K]
theorem difference (P : MvPolynomial I K) (z : I → K) (B : AddSubgroup (I → K))
    (locus : ∀ x, x ∈ B ↔ eval (x+z) P = 0)
    (σ : K ≃+* K) (L : I → MvPolynomial I K) (add : ∀ i, additive (L i))
    (u : I → K) (forward : ∀ x, eval x P = 0 →
      eval (u + fun i => eval (σ ∘ x) (L i)) P = 0) :
    ∀ x ∈ B, (fun i => eval (σ ∘ x) (L i)) ∈ B := by
  let F (x : I → K) := u + fun i => eval (σ ∘ x) (L i)
  have incl (x) (hx : x ∈ B) : F (x+z) - z ∈ B := by
    rw [locus,sub_add_cancel]
    exact forward _ ((locus x).mp hx)
  intro x hx
  have e := B.sub_mem (incl x hx) (incl 0 B.zero_mem)
  rw [zero_add,sub_sub_sub_cancel_right] at e
  have E : F (x+z) - F z = (fun i => eval (σ ∘ x) (L i)) := by
    unfold F
    rw [add_sub_add_left_eq_sub,show σ ∘ (x+z) = σ ∘ x + σ ∘ z by ext; simp]
    funext i
    rw [Pi.sub_apply,add i,add_sub_cancel_right]
  exact E ▸ e
variable [Fintype I] [LinearOrder (Option I)] [Infinite K] [IsAlgClosed K]
theorem affine (p : ℕ) [Fact p.Prime] [CharP K p]
    (P : MvPolynomial (Option I) K) (irr : Irreducible P)
    (H : AddSubgroup (Option I → K))
    (dense : ∀ c : MvPolynomial I K, (∀ y ∈ H, eval (y ∘ some) c = 0) → c = 0)
    (z : Option I → K) (inside : ∀ y ∈ H, eval (y+z) P = 0)
    (σ : K ≃+* K) (L : Option I → MvPolynomial (Option I) K) (add : ∀ i, additive (L i))
    (u : Option I → K) (forward : ∀ x, eval x P = 0 →
      eval (u + fun i => eval (σ ∘ x) (L i)) P = 0)
    (cap : ∀ i j, (axis (L i) j).natDegree ≤ p)
    (lo : ∀ i j, i < j → (axis (L i) j).coeff 1 = 0)
    (diag : ∀ i, (axis (L i) i).coeff 1 ≠ 0) :
    ∃ a b : K, a ≠ 0 ∧ aeval L (tr z P) =
      C a * map σ.toRingHom (tr z P) + C b * (map σ.toRingHom (tr z P))^p := by
  obtain ⟨ir,B,h⟩ := II136.coset P irr H dense z inside
  exact II134.full p B _ ir (fun x => by rw [h,evalTr]) σ L add
    (difference P z B h σ L add u forward) cap lo diag
