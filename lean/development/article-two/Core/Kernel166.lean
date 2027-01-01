import Core.Chain166
import Core.KCompare166
noncomputable section
namespace II166
open Polynomial Finset II106 II150
open scoped Classical
variable {Ω : Type} [Field Ω] {l : ℕ} [hp : Fact l.Prime] [CharP Ω l]

def tower (l : ℕ) [Fact l.Prime] [CharP Ω l] (σ : Ω ≃+* Ω) (A B : ℕ → ℕ → Ω)
    (n : ℕ) : (Fin n → Ω) →+ (Fin n → Ω) :=
  AddMonoidHom.mk' (fun x => chain l A B n (σ ∘ x)) (by
    intro x y
    rw [show σ ∘ (x+y) = σ ∘ x + σ ∘ y by ext; simp,chainAdd])

def nilpotents {X : Type} [AddCommGroup X] (F : X →+ X) : AddSubgroup X where
  carrier := {x | ∃ n : ℕ, 0 < n ∧ F^[n] x = 0}
  zero_mem' := ⟨1,by decide,F.map_zero⟩
  add_mem' := by
    rintro x y ⟨m,hm,hx⟩ ⟨n,hn,hy⟩
    refine ⟨m+n,by omega,?_⟩
    have H (k : ℕ) : F^[k] (x+y) = F^[k] x + F^[k] y := by
      induction k with
      | zero => rfl
      | succ k ih => simp only [Function.iterate_succ_apply',ih,map_add]
    rw [H,Function.iterate_add_apply,Function.iterate_add_apply,hy,
      Function.iterate_fixed F.map_zero,add_zero,← Function.iterate_add_apply,
      Nat.add_comm,Function.iterate_add_apply,hx,Function.iterate_fixed F.map_zero]
  neg_mem' := by
    rintro x ⟨m,hm,hx⟩
    have H (k : ℕ) : F^[k] (-x) = -F^[k] x := by
      induction k with
      | zero => rfl
      | succ k ih => simp only [Function.iterate_succ_apply',ih,map_neg]
    exact ⟨m,hm,by rw [H,hx,neg_zero]⟩

theorem stable {X : Type} [AddCommGroup X] (F : X →+ X) (x : X) (hx : x ∈ nilpotents F) :
    F x ∈ nilpotents F := by
  obtain ⟨m,hm,e⟩ := hx
  exact ⟨m,hm,by rw [← Function.iterate_succ_apply,Function.iterate_succ_apply',e,map_zero]⟩

omit [CharP Ω l] in
theorem lastAxis (A B : ℕ → ℕ → Ω) (n : ℕ)
    (T : ∀ i k, i < k → A i k = 0 ∧ B i k = 0) (hb : B n n = 0) (x : Ω) :
    chain l A B (n+1) (Pi.single (Fin.last n) x) = Pi.single (Fin.last n) (A n n*x) := by
  funext i
  rw [axis]
  by_cases h : i = Fin.last n
  · simp [h,hb]
  · have H : i.val < n := by
      have ne : i.val ≠ n := fun e => h (Fin.ext e)
      omega
    simp [Pi.single_eq_of_ne h,(T _ _ H).1,(T _ _ H).2]

variable {C E : Type} [Field C] [Field E] [CharP C l] {q : ℕ}
    {I : Type} {G : I → Type} {t : Data l q I G}
    (w : World C Ω E) (c : I) (m : ℕ)

def delta (t : Data l q I G) :=
  (Polynomial.X * (red C (t.A c)).derivative).eval₂ w.c (w.x^m) / weightAt w m (t.A c)

structure Shape (t : Data l q I G) (A B : ℕ → ℕ → Ω) : Prop where
  tri : ∀ i k, i < k → A i k = 0 ∧ B i k = 0
  diag : ∀ n, A n n = (q:Ω)^n * weightAt w m (t.A c)
  start : B 0 0 ≠ 0
  rest : ∀ n, 1 ≤ n → B n n = 0
  sub : ∀ n, 1 ≤ n → A n (n-1) =
    (q:Ω)^(n-1)*weightAt w m (t.A c)*
      (delta w c m t + ((n-1:ℕ):Ω) * (q:Ω)⁻¹ * (Nat.choose q 2:Ω))

variable [Infinite Ω]
theorem impossible (h : Local21 t w) (cop : Nat.Coprime q l) (hm : valid l q m)
    {A B : ℕ → ℕ → Ω} (s : Shape w c m t A B)
    {n : ℕ} (hn : 1 ≤ n) (P : Fin (n+1) → Polynomial Ω) (M : ℕ)
    (mon : (P (Fin.last n)).Monic) (deg : (P (Fin.last n)).natDegree = M)
    (eq : ∀ y, ∑ i, (P i).eval (linearized l A B (n+1) y i) =
      (A n n)^M * ∑ i, ((P i).map w.σ.toRingHom).eval (y i))
    (nz : ∃ i, (P i).coeff 1 ≠ 0) : False := by
  let u (i : Fin (n+1)) := (P i).coeff 1
  obtain ⟨i,hi,e⟩ := largest A (fun i k lt => (s.tri i k lt).1) u nz
  have H := linearTerms A B P w.σ _ eq
  let k : Fin (n+1) := ⟨n-1,by omega⟩
  apply kCompare w h cop c m hm i n M hn (u i) (u k) hi
  · rw [← s.diag,← s.diag]
    exact e.symm.trans (H i)
  · intro hm'
    have one : u (Fin.last n) = 1 := by
      unfold u
      rw [← hm',← deg]
      exact mon
    have D := (previous hn A (fun i k lt => (s.tri i k lt).1) u one).symm.trans (H k)
    rw [hm',pow_one,s.diag,s.diag,s.sub n hn] at D
    exact D
end II166
