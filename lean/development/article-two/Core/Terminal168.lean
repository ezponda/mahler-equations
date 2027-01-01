import Core.Scalar168
import Core.Exclude141
namespace II168
open II106 II150 II131 II140 Polynomial Finset
open scoped Classical
variable {J Ω : Type} [Field Ω] [Fintype J] {l n : ℕ} [hp : Fact l.Prime]

private theorem axes (A B D : J → Ω) (R : J × Fin n → Polynomial Ω)
    (add : ∀ i, AdditiveEval (R i)) (σ : Ω ≃+* Ω) (lam mu : Ω)
    (law : ∀ y, ∑ i, (R i).eval (lines l A B D n y i) =
      lam * (∑ i, ((R i).map σ.toRingHom).eval (y i)) +
      mu * (∑ i, ((R i).map σ.toRingHom).eval (y i))^l)
    (i : J × Fin n) (x : Ω) :
    (R i).eval (A i.1*x+B i.1*x^l) +
    (if h : i.2.val+1 < n then (R (i.1,⟨i.2.val+1,h⟩)).eval (D i.1*x) else 0) =
    lam * ((R i).map σ.toRingHom).eval x + mu * ((R i).map σ.toRingHom).eval x ^ l := by
  have zero (u) : (R u).eval 0 = 0 := by
    have e := add u 0 0
    rw [add_zero] at e
    exact (add_left_cancel (show (R u).eval 0 + (R u).eval 0 = (R u).eval 0 + 0 by rw [← e,add_zero]))
  have zm (u) : ((R u).map σ.toRingHom).eval 0 = 0 := by
    rw [← coeff_zero_eq_eval_zero,coeff_map,coeff_zero_eq_eval_zero,zero,map_zero]
  let y := (Pi.single i x : J × Fin n → Ω)
  have ys : y i = x := by simp [y]
  have yn (u) (h : u ≠ i) : y u = 0 := Pi.single_eq_of_ne h _
  have rhs : ∑ u, ((R u).map σ.toRingHom).eval (y u) = ((R i).map σ.toRingHom).eval x := by
    rw [sum_eq_single_of_mem i (mem_univ i),ys]
    intro u _ h
    rw [yn u h,zm]
  have first : ∑ u, (R u).eval (A u.1*y u+B u.1*(y u)^l) = (R i).eval (A i.1*x+B i.1*x^l) := by
    rw [sum_eq_single_of_mem i (mem_univ i),ys]
    intro u _ h
    rw [yn u h,zero_pow hp.out.ne_zero,mul_zero,mul_zero,add_zero,zero]
  let extra (u : J × Fin n) := (R u).eval (if h : 0 < u.2.val then
    D u.1 * y (u.1,⟨u.2.val-1,by omega⟩) else 0)
  have other (u : J × Fin n) (h : extra u ≠ 0) :
      u.1 = i.1 ∧ u.2.val = i.2.val+1 := by
    unfold extra at h
    split at h
    · rename_i hu
      have e : (u.1,⟨u.2.val-1,by omega⟩) = i := by
        by_contra he
        rw [yn _ he,mul_zero,zero] at h
        contradiction
      have eu := congrArg (fun z : J × Fin n => z.2.val) e
      have ef := congrArg Prod.fst e
      exact ⟨ef,by dsimp only at eu; omega⟩
    exact (h (zero _)).elim
  have second : ∑ u, extra u =
      if h : i.2.val+1 < n then (R (i.1,⟨i.2.val+1,h⟩)).eval (D i.1*x) else 0 := by
    split
    · rename_i hi
      let v : J × Fin n := (i.1,⟨i.2.val+1,hi⟩)
      rw [sum_eq_single_of_mem v (mem_univ v)]
      · simp [extra,v,y]
      intro u _ h
      by_contra e
      exact h (Prod.ext (other u e).1 (Fin.ext (other u e).2))
    apply sum_eq_zero
    intro u _
    by_contra e
    have he := (other u e).2
    omega
  have z := law y
  rw [rhs] at z
  rw [← first,← second,← sum_add_distrib,← z]
  exact sum_congr rfl fun u _ => (add u _ _).symm
variable {C E I : Type} [Field C] [Field E] [IsAlgClosed Ω] [CharP Ω l]
    {q : ℕ} {G : I → Type} {t : Data l q I G}
theorem terminal (w : World C Ω E) (loc : Local21 t w) (c : J → I) (m : J → ℕ)
    (hm : ∀ i, valid l q (m i)) {n : ℕ} (R : J × Fin n → Polynomial Ω)
    (add : ∀ i, AdditiveEval (R i)) (lam mu : Ω) :
    let A := fun i => weightAt w (m i) (t.A (c i))
    let B := fun i => weightAt w (m i) (t.B (c i))
    let D := fun i => weightAt w (m i) (t.D (c i))
    (∀ y, ∑ i, (R i).eval (lines l A B D n y i) =
      lam * (∑ i, ((R i).map w.σ.toRingHom).eval (y i)) +
      mu * (∑ i, ((R i).map w.σ.toRingHom).eval (y i))^l) →
    (∀ i, 0 < i.2.val → R i = 0) ∧ ∀ i,
      (R i).comp (block l (A i.1) (B i.1)) = (block l lam mu).comp ((R i).map w.σ.toRingHom) := by
  intro A B D law
  have E := axes A B D R add w.σ lam mu law
  have alone (i : J × Fin n)
      (no : ∀ h : i.2.val+1 < n, R (i.1,⟨i.2.val+1,h⟩) = 0) :
      (R i).comp (block l (A i.1) (B i.1)) = (block l lam mu).comp ((R i).map w.σ.toRingHom) := by
    apply Polynomial.funext
    intro x
    have e := E i x
    split at e
    · rename_i h
      rw [no h,eval_zero] at e
      simpa [block,eval_comp] using e
    simpa [block,eval_comp] using e
  have z (i : J × Fin n) (pos : 0 < i.2.val) : R i = 0 := by
    induction i using WellFounded.induction (measure (fun i : J × Fin n => n - i.2.val)).wf with
    | h i ih =>
      have ei := alone i (by
        intro h
        apply ih
        · change n - (i.2.val+1) < n - i.2.val
          omega
        · exact Nat.succ_pos _)
      let j : J × Fin n := (i.1,⟨i.2.val-1,by omega⟩)
      apply II141.exclude (p:=l) (R i) (R j) w.σ (A i.1) (B i.1) (D i.1) lam mu
        (loc.2.1 _ _ (hm i.1)).1 _ (loc.2.2.2 _ _ (hm i.1)).1 (add i) (add j) ei
      · apply Polynomial.funext
        intro x
        have h : j.2.val+1 < n := by dsimp [j]; omega
        have he : (j.1,⟨j.2.val+1,h⟩) = i := Prod.ext rfl (Fin.ext (Nat.sub_add_cancel pos))
        have e := E j x
        rw [dite_eq_left h,he] at e
        simpa [block,eval_comp,j] using e
      intro f hf a b e
      exact (loc.2.2.1 (c i.1) _ (c i.1) _ (hm i.1) (hm i.1) f hf 1 one_ne_zero a b
        (by rw [map_one,one_mul]; exact e)).1
  exact ⟨z,fun i => alone i fun _ => z _ (Nat.succ_pos _)⟩
end II168
