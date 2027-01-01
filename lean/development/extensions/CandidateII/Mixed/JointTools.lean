import CandidateII.Mixed.ScalarInduction
import Core.Matrix169

/-!
# Tools for the product of the variable group and the constant group

* `eval_mem`: polynomials in members of a subring of functions are in the subring.
* `polyIn_pull`: polynomial functions of the coordinates of a factor.
* `inj_change`: algebraic independence is invariant under a formally invertible polynomial change.
* `prod_dense`: density of nested unions of kernels in a product (second paragraph of Lemma
  `mixed:gluing`: "any two points of these unions lie in a common `K_h`").
-/

set_option autoImplicit false

noncomputable section
namespace CandidateII.Mixed

open MvPolynomial

section General
variable {Ω E : Type} [Field Ω] [Field E]

/-- A polynomial in members of a subring of functions that contains the constants. -/
theorem eval_mem {G I : Type} (ι : Ω →+* E) {A : Subring (G → E)} (hA : ∀ a, (fun _ => ι a) ∈ A)
    (φ : I → G → E) (hφ : ∀ i, φ i ∈ A) (P : MvPolynomial I Ω) :
    (fun g => eval₂Hom ι (fun i => φ i g) P) ∈ A := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    simp only [eval₂Hom_C]
    exact hA a
  | add P Q hP hQ =>
    simp only [map_add]
    exact A.add_mem hP hQ
  | mul_X P i hP =>
    simp only [map_mul, eval₂Hom_X']
    exact A.mul_mem hP (hφ i)

/-- Polynomial functions on a factor of a product. -/
theorem polyIn_pull {G G' Key Key' : Type} {ι : Ω →+* E} {Z : G → Key → E} {Z' : G' → Key' → E}
    (pr : G' → G) (e : Key → Key') {S : Set Key} {S' : Set Key'} (h : ∀ k ∈ S, e k ∈ S')
    (hZ : ∀ g, ∀ k, Z' g (e k) = Z (pr g) k) {f : G → E} (hf : f ∈ polyIn ι Z S) :
    (fun g => f (pr g)) ∈ polyIn ι Z' S' := by
  obtain ⟨P, hP⟩ := mem_polyIn.mp hf
  have H := eval_mem ι (A := polyIn ι Z' S') const_mem_polyIn
    (fun (k : S) g => Z' g (e k.val)) (fun k => coord_mem_polyIn (h k.val k.2)) P
  convert H using 1
  funext g
  rw [← hP (pr g)]
  congr 2
  funext k
  exact (hZ g k.val).symm

/-- A formally invertible polynomial change of the coordinates. -/
theorem inj_change {A B : Type} (ι : Ω →+* E) (x : A → E) (y : B → E)
    (p : B → MvPolynomial A Ω) (q : A → MvPolynomial B Ω)
    (h1 : ∀ k, x k = eval₂Hom ι y (q k)) (h2 : ∀ k, bind₁ p (q k) = X k)
    (H : Function.Injective (eval₂Hom ι y)) : Function.Injective (eval₂Hom ι x) := by
  rw [injective_iff_map_eq_zero] at H ⊢
  intro P hP
  have e1 : eval₂Hom ι y (bind₁ q P) = 0 := by
    rw [eval₂Hom_bind₁, ← hP]
    congr 2
    funext k
    exact (h1 k).symm
  have e2 := H _ e1
  have e3 : bind₁ p (bind₁ q P) = P := by
    rw [bind₁_bind₁]
    simp only [h2]
    exact aeval_X_left_apply P
  rw [← e3, e2, map_zero]

/-- The change acts on a part of the coordinates only. -/
theorem inj_change_left {A B B' : Type} (ι : Ω →+* E) (x : A → E) (y : B → E) (z : B' → E)
    (p : B → MvPolynomial A Ω) (q : A → MvPolynomial B Ω)
    (h1 : ∀ k, x k = eval₂Hom ι y (q k)) (h2 : ∀ k, bind₁ p (q k) = X k)
    (H : Function.Injective (eval₂Hom ι (Sum.elim y z))) :
    Function.Injective (eval₂Hom ι (Sum.elim x z)) := by
  refine inj_change ι _ _ (Sum.elim (fun k => rename Sum.inl (p k)) (fun k => X (Sum.inr k)))
    (Sum.elim (fun k => rename Sum.inl (q k)) (fun k => X (Sum.inr k))) ?_ ?_ H
  · rintro (k | k)
    · rw [Sum.elim_inl, Sum.elim_inl, eval₂Hom_rename, Sum.elim_comp_inl]
      exact h1 k
    · rw [Sum.elim_inr, Sum.elim_inr, eval₂Hom_X', Sum.elim_inr]
  · rintro (k | k)
    · rw [Sum.elim_inl, bind₁_rename, Sum.elim_comp_inl]
      have e : bind₁ (fun k => rename (Sum.inl : A → A ⊕ B') (p k)) (q k) =
          rename Sum.inl (bind₁ p (q k)) := by
        rw [rename_bind₁]
      rw [e, h2, rename_X]
    · rw [Sum.elim_inr, bind₁_X_right, Sum.elim_inr]

/-- Two dense sets have a dense product. -/
theorem prod_dense_sets {B B' : Type} (S : Set (B → Ω)) (S' : Set (B' → Ω))
    (h : ∀ P : MvPolynomial B Ω, (∀ x ∈ S, eval x P = 0) → P = 0)
    (h' : ∀ P : MvPolynomial B' Ω, (∀ x ∈ S', eval x P = 0) → P = 0)
    (P : MvPolynomial (B ⊕ B') Ω) (hP : ∀ x ∈ S, ∀ y ∈ S', eval (Sum.elim x y) P = 0) : P = 0 := by
  let e := sumAlgEquiv Ω B B'
  have ev : ∀ (x : B → Ω) (y : B' → Ω) (Q : MvPolynomial (B ⊕ B') Ω),
      eval x (MvPolynomial.map (eval y) (e Q)) = eval (Sum.elim x y) Q := by
    intro x y Q
    induction Q using MvPolynomial.induction_on with
    | C a => simp [e, sumAlgEquiv_C_inl]
    | add P Q hP hQ => simp only [map_add, hP, hQ]
    | mul_X P i hP =>
      rw [map_mul, map_mul, map_mul, hP, map_mul]
      congr 1
      cases i <;> simp [e, sumAlgEquiv_X_inl, sumAlgEquiv_X_inr]
  apply e.injective
  rw [map_zero]
  ext m : 1
  suffices H0 : (e P).coeff m = 0 by simpa using H0
  apply h'
  intro y hy
  have H := h (MvPolynomial.map (eval y) (e P)) fun x hx => by rw [ev]; exact hP x hx y hy
  have h2 : (MvPolynomial.map (eval y) (e P)).coeff m = 0 := by
    rw [H]
    simp
  rwa [MvPolynomial.coeff_map] at h2

variable {G G' B B' : Type} [AddCommGroup G] [AddCommGroup G']

theorem level_mono (F : G →+ G) {m n : ℕ} (h : m ≤ n) {x : G} (hx : x ∈ II168.level F m) :
    x ∈ II168.level F n := by
  change F^[n] x = 0
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_comm, Function.iterate_add_apply, show F^[m] x = 0 from hx]
  exact Function.iterate_fixed F.map_zero _

theorem prod_iterate (F : G →+ G) (F' : G' →+ G') (n : ℕ) (x : G × G') :
    (F.prodMap F')^[n] x = (F^[n] x.1, F'^[n] x.2) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply, ih]; rfl

/-- The kernels of the iterates of a product map are dense when those of the factors are. -/
theorem prod_dense (F : G →+ G) (F' : G' →+ G') (π : G →+ (B → Ω)) (π' : G' →+ (B' → Ω))
    (h : ∀ P : MvPolynomial B Ω, (∀ n, ∀ x ∈ II168.level F n, eval (π x) P = 0) → P = 0)
    (h' : ∀ P : MvPolynomial B' Ω, (∀ n, ∀ x ∈ II168.level F' n, eval (π' x) P = 0) → P = 0)
    (P : MvPolynomial (B ⊕ B') Ω)
    (hP : ∀ n, ∀ x ∈ II168.level (F.prodMap F') n,
      eval (Sum.elim (π x.1) (π' x.2)) P = 0) : P = 0 := by
  refine prod_dense_sets {y | ∃ n, ∃ x ∈ II168.level F n, π x = y}
    {y | ∃ n, ∃ x ∈ II168.level F' n, π' x = y} (fun P H => h P fun n x hx => H _ ⟨n, x, hx, rfl⟩)
    (fun P H => h' P fun n x hx => H _ ⟨n, x, hx, rfl⟩) P ?_
  rintro _ ⟨n, x, hx, rfl⟩ _ ⟨m, y, hy, rfl⟩
  refine hP (max n m) (x, y) ?_
  change (F.prodMap F')^[max n m] (x, y) = 0
  rw [prod_iterate]
  exact Prod.ext (level_mono F (le_max_left n m) hx) (level_mono F' (le_max_right n m) hy)

end General

end CandidateII.Mixed
