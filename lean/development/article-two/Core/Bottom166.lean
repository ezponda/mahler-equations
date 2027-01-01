import Core.Def166
noncomputable section
namespace II166
open II164
open II105 II106 II108 II150 II151 II153 II155 II156 II161 Finset MvPolynomial
open scoped Classical
variable {K L : Type} [Field K] [CharZero K] [NormedField L]
    {l q m M J v w : ℕ} [hp : Fact l.Prime] [NormedAlgebra ℚ_[l] L]
    {j : K →+* L} {I : Type} {G : I → Type} {N : I → Set (K × K)}
    {t : Data l q I G} {u : Fin m → Index q G N}

open II154 II159 II162
variable {R : Subring K}

open II157 II119

variable {T : Tags N G} {d : Pair l j T J} {C : Type} [Field C] [Algebra (ZMod l) C]
    {s : Columns l j G} {i : Fin s.count}
variable (g : Grid t j u M J) (a : Model t d) (gp : g.par = a.par)
    (r : LocalRows C g.columns.dim) (rep : Represents g a gp r)
    (w : Setup C q) [CharP C l]

include rep in
theorem bottomSum (y : Fin g.columns.count → O C) (i : Fin g.columns.count) :
    II164.bottom g r w y i = ∑ e : Inputs d g i, if e.1.val = 1 ∨ e.1.val = l then
      II155.i C (atSite C l j (g.columns.site i) (factor t d (g.columns.block i).1
        (g.columns.order i) (II159.pos g a gp i) e)) *
        (if e.1.val = l then (w.σ (y (wire g a gp i e)))^l else w.σ (y (wire g a gp i e)))
      else 0 := by
  let k := g.columns.index.symm ⟨i,⟨0,(g.layout i).2.1⟩⟩
  let x := w.world.σ ∘ seed g y
  let f := eval₂Hom (II155.i C) x
  have he := rep k
  unfold k at he
  rw [Equiv.apply_symm_apply] at he
  have E := ratJump (circuit g a gp i) 0 (r.d k) (r.p k) (r.good k) he
    (Xs g.columns C) 0 (fun _ _ h => False.elim (Nat.not_lt_zero _ h))
  have ev (u : Fin g.columns.dim → Poly C g.columns) (P : Poly C g.columns) :
      f (aeval (R:=RatFunc C) u P) = eval₂Hom (II155.i C) (f ∘ u) P := by
    induction P using MvPolynomial.induction_on with
    | C b => simp [f]
    | add p q hp hq => simp only [map_add,hp,hq]
    | mul_X p k ih => rw [map_mul,map_mul,ih,map_mul,aeval_X]; simp
  have ex : f ∘ Xs g.columns C = x := by funext b; simp [f,Xs]
  have ez : f ∘ (0 : Fin g.columns.dim → Poly C g.columns) = 0 := by funext b; simp
  have H := congrArg f E
  rw [map_sub,ev,ev,ex,ez,map_sum] at H
  refine H.trans ?_
  apply Finset.sum_congr rfl
  intro e _
  change Inputs d g i at e
  have ep (b : Fin g.columns.count) : 0 < g.columns.len b := (g.layout b).2.1
  simp only [circuit,pow_zero,pow_one,vec,WittVector.coeff_mk,ep,↓reduceDIte,
    Pi.zero_apply,zero_pow hp.out.ne_zero,sub_zero]
  split
  · split <;> simp [f,Xs,x,seed] <;> exact Or.inl rfl
  · exact map_zero f

include rep in
theorem bottomAdd [CharP (O C) l] (x y : Fin g.columns.count → O C) :
    bottom g r w (x+y) = bottom g r w x + bottom g r w y := by
  funext i
  simp only [Pi.add_apply,bottomSum g a gp r rep w,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  split
  · split <;> simp [map_add,add_pow_char,mul_add]
  · simp
end II166
