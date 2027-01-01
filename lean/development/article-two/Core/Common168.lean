import Core.Initial168
import Core.Terminal168
import Core.Rigid168
noncomputable section
namespace II168
open II106 II150 II155
open scoped Classical
variable {C I J : Type} [Field C] [IsAlgClosed C] {G : I → Type}
    {l q n : ℕ} [hp : Fact l.Prime] [CharP C l] [Algebra (ZMod l) C]
    [Algebra.IsAlgebraic (ZMod l) C] [CharP (O C) l] [Fintype J]
    {t : Data l q I G} (w : Setup C q) (loc : Local21 t w.world)
    (c : J → I) (m : J → ℕ) (hm : ∀ i, valid l q (m i))

def coeffs (w : Setup C q) (c : J → I) (m : J → ℕ) (P : I → Polynomial ℚ) (i : J) :=
  weightAt w.world (m i) (P (c i))

include loc hm in
theorem common (x : J × Fin (n+1) → E C)
    (h : Relation l w.world.inc w.σ x
      (lines l (coeffs w c m t.A) (coeffs w c m t.B) (coeffs w c m t.D) (n+1))) :
    ∃ (P : Polynomial (O C)) (γ : J → ZMod l) (j : J) (b : O C),
      P.coeff 1 ≠ 0 ∧ II131.AdditiveEval P ∧ γ j ≠ 0 ∧
      (∀ k, γ k ≠ 0 → c k = c j ∧ m k = m j) ∧
      ∑ k, (Polynomial.C (w.world.c (algebraMap (ZMod l) C (γ k))) * P).eval₂
        w.world.inc (x (k,0)) = w.world.inc b := by
  obtain ⟨R,add,⟨⟨j,u⟩,lin⟩,⟨b,sum⟩,lam,mu,_,law⟩ := h
  obtain ⟨zero,eq⟩ := terminal w.world loc c m hm R add lam mu law
  have E : u = 0 := by
    by_contra ne
    rw [zero (j,u) (Fin.pos_of_ne_zero ne),Polynomial.coeff_zero] at lin
    exact lin rfl
  subst u
  let P := R (j,0)
  have ex (k : J) : ∃ γ : ZMod l,
      R (k,0) = Polynomial.C (w.world.c (algebraMap (ZMod l) C γ)) * P ∧
      (γ ≠ 0 → c k = c j ∧ m k = m j) := by
    by_cases h : R (k,0) = 0
    · exact ⟨0,by simp [h]⟩
    obtain ⟨s,r,γ,_,f⟩ := compareBlocks t w loc (i:=c j) (k:=c k) (hm j) (hm k)
      (add (j,0)) (add (k,0)) lin h (eq (j,0)) (eq (k,0))
    exact ⟨γ,f,fun _ => ⟨s.symm,r.symm⟩⟩
  choose γ hg hs using ex
  refine ⟨P,γ,j,b,lin,add _,?_,hs,?_⟩
  · intro h
    have e := hg j
    rw [h,map_zero,map_zero,map_zero,zero_mul] at e
    simp [e] at lin
  · rw [Fintype.sum_prod_type] at sum
    refine Eq.trans ?_ sum
    apply Finset.sum_congr rfl
    intro k _
    rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_univ _),← hg k]
    intro i _ ne
    rw [zero (k,i) (Fin.pos_of_ne_zero ne),Polynomial.eval₂_zero]
end II168
