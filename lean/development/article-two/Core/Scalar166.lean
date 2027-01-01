import Core.Chain166
import Core.Surj164
namespace II166
open MvPolynomial
theorem scalar {Ω : Type} [Field Ω] [IsAlgClosed Ω] {l : ℕ} [hp : Fact l.Prime] [CharP Ω l]
    (σ : Ω ≃+* Ω) (A B : ℕ → ℕ → Ω) (ha : A 0 0 ≠ 0) (hb : B 0 0 ≠ 0) :
    KDense (fun x : Fin 1 → Ω => chain l A B 1 (σ ∘ x)) := by
  classical
  intro P van
  let f (x : Ω) := A 0 0 * σ x + B 0 0 * (σ x)^l
  let F (x : Fin 1 → Ω) := chain l A B 1 (σ ∘ x)
  have iter (n : ℕ) (x : Ω) : F^[n] (fun _ => x) = fun _ => f^[n] x := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply',ih,Function.iterate_succ_apply']
      funext i
      have hi : i = 0 := Subsingleton.elim _ _
      simp [F,chain,f,hi]
  have repr (Q : MvPolynomial (Fin 1) Ω) :
      ∃ p : Polynomial Ω, ∀ x : Fin 1 → Ω, eval x Q = p.eval (x 0) := by
    induction Q using MvPolynomial.induction_on with
    | C a => exact ⟨Polynomial.C a,by simp⟩
    | add Q R hQ hR =>
      obtain ⟨p,hp⟩ := hQ
      obtain ⟨r,hr⟩ := hR
      exact ⟨p+r,by simp [hp,hr]⟩
    | mul_X Q i hQ =>
      obtain ⟨p,he⟩ := hQ
      have hi : i = 0 := Subsingleton.elim _ _
      exact ⟨p*Polynomial.X,by simp [he,hi]⟩
  obtain ⟨p,he⟩ := repr P
  have z : p = 0 := by
    by_contra hn
    apply II164.infinite (l:=l) σ _ _ ha hb
    refine p.roots.toFinset.finite_toSet.subset ?_
    rintro x ⟨n,hx⟩
    rw [Finset.mem_coe,Multiset.mem_toFinset,Polynomial.mem_roots hn]
    change p.eval x = 0
    rw [← show eval (fun _ => x) P = p.eval x from he _]
    apply van
    refine ⟨n+1,by omega,?_⟩
    change F^[n+1] (fun _ => x) = 0
    change f^[n] x = 0 at hx
    rw [iter,Function.iterate_succ_apply',hx]
    funext i
    simp [f,hp.out.ne_zero]
  apply MvPolynomial.funext
  intro x
  rw [he,z,Polynomial.eval_zero,map_zero]
end II166
