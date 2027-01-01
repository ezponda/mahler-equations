import Core.Witt242
noncomputable section
namespace II243
open scoped Classical
open II242 MvPolynomial
variable {K : Type} [Field K] {l n : ℕ} [hp : Fact l.Prime] [CharP K l]
local notation "I" => Fin n
variable (p : Layout K n l)
def Properties : Prop :=
  (aeval (R:=K) (run p (X (R:=K)))).toRingHom.Finite ∧
  (∀ (E : Type) [Field E] [Algebra K E] [CharP E l] [IsAlgClosed E],
    Function.Surjective (run p (A:=E))) ∧
  (∀ (A : Type) [CommRing A] [Algebra K A] [CharP A l], ∀ x y : I → A,
    (∀ i, lit p i → x i = y i) → ∀ i, lit p i → run p x i = run p y i) ∧
  ∃ U : I → MvPolynomial I K, ∀ (A : Type) [CommRing A] [Algebra K A] [CharP A l],
    let g := fun (x : I → A) i => if lit p i then x i else run p x i
    Function.LeftInverse (fun z i => aeval z (U i)) g ∧
    Function.RightInverse (fun z i => aeval z (U i)) g
theorem geometric (v : valid p) : Properties p := by
  have E (i) : (row p).b i = 0 ↔ ¬lit p i := by
    simp [lit,row,lead,pow_eq_zero_iff (pow_ne_zero _ hp.out.ne_zero)]
  refine ⟨?_,?_,?_,?_⟩
  · rw [agrees p v]
    exact II210.finite (row p)
  · intro B _ _ _ _
    let r := row p
    have h (i : I) (z : B) : ∃ x : B, algebraMap K B (r.a i)*x+algebraMap K B (r.b i)*x^l=z := by
      have nz := (map_ne_zero_iff _ (algebraMap K B).injective).mpr (r.nz i)
      by_cases b : algebraMap K B (r.b i) = 0
      · exact ⟨z/algebraMap K B (r.a i),by simp [b,mul_div_cancel₀ z nz]⟩
      obtain ⟨S,hs,e⟩ := II164.linearized (l:=l) _ _ nz b z
      obtain ⟨x,hx⟩ := Finset.card_pos.mp (hs.symm ▸ hp.out.pos : 0 < S.card)
      exact ⟨x,(e x).mp hx⟩
    choose pick law using h
    rw [show run p (A:=B) = II210.value r from funext (agrees p v)]
    exact fun z => II210.solve r z pick law
  · intro B _ _ _ x y eq i hi
    rw [agrees p v,agrees p v]
    apply II210.scalar (row p) x y _ i
    · exact fun z => (E i).mp z hi
    intro j h
    exact eq j (by by_contra hn; exact h ((E j).mpr hn))
  obtain ⟨U,hu⟩ := II210.inverse (row p)
  refine ⟨U,fun B _ _ _ => ?_⟩
  intro g
  have H : g = II210.value (II210.splitRow (row p)) := by
    funext x i
    unfold g
    rw [II210.split_value,E,agrees p v x]
    by_cases h : lit p i <;> simp [h]
  rw [H]
  exact hu B
end II243
