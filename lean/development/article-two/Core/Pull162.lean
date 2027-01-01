import Core.Action162
import Core.Base162
import Core.Rank162
import Core.Tower162
import Core.Shift162
noncomputable section
namespace II162
open II105 II106 II108 II150 II151 II153 II155 II156 II161 Finset MvPolynomial
open scoped Classical
variable {K L : Type} [Field K] [CharZero K] [NormedField L]
    {l q m M J v w : ℕ} [hp : Fact l.Prime] [NormedAlgebra ℚ_[l] L]
    {j : K →+* L} {I : Type} {G : I → Type} {N : I → Set (K × K)}
    {t : Data l q I G} {u : Fin m → Index q G N}


open II154 II159
variable {R : Subring K}

open II157 II119

variable {T : Tags N G} {d : Pair l j T J} {C : Type} [Field C] [Algebra (ZMod l) C]
    {s : Columns l j G} {i : Fin s.count}

abbrev Alg (s : Columns l j G) (C : Type) [Field C] := MvPolynomial (Fin s.dim) (O C)
def pull {n : ℕ} (r : LocalRows C n) (w : Setup C q) :
    MvPolynomial (Fin n) (O C) →+* MvPolynomial (Fin n) (O C) :=
  eval₂Hom (MvPolynomial.C.comp w.σ.symm.toRingHom) (fun k =>
    MvPolynomial.map (w.σ.symm.toRingHom.comp (II155.i C)) (r.coords k))
variable (g : Grid t j u M J) (a : Model t d) (gp : g.par = a.par)
    (r : LocalRows C g.columns.dim) (rep : Represents g a gp r)
    (w : Setup C q)

omit [CharZero K] [Algebra (ZMod l) C] in
theorem pullEval (x : Fin g.columns.dim → E C) (P : Alg g.columns C) :
    w.a.τ (eval₂Hom (inc C) x (pull r w P)) =
      eval₂Hom (inc C) (act (II155.rf C) r (w.a.τ ∘ x)) P := by
  have inv (z : O C) : w.a.τ (inc C (w.σ.symm z)) = inc C z := by
    rw [← w.comm,RingEquiv.apply_symm_apply]
  induction P using MvPolynomial.induction_on with
  | C z => simp [pull,inv]
  | add p q hp hq => simp only [map_add,hp,hq]
  | mul_X p k ih =>
    rw [map_mul,map_mul,map_mul,ih,map_mul]
    congr 1
    rw [pull,eval₂Hom_X',eval₂Hom_X',act]
    generalize r.coords k = Q
    induction Q using MvPolynomial.induction_on with
    | C z => simp [inv,II155.i,inc_base]
    | add p q hp hq => simp only [map_add,hp,hq]
    | mul_X p b h => simp only [map_mul,h,map_X,eval₂Hom_X',Function.comp_apply]

theorem masked {n : ℕ} (p : MvPolynomial (Fin n) (RatFunc C))
    (ok : Fin n → Prop) [DecidablePred ok] (S : Subring (MvPolynomial (Fin n) (O C)))
    (hs : ∀ a, MvPolynomial.C a ∈ S) (hx : ∀ k, ok k → X k ∈ S) :
    MvPolynomial.map (w.σ.symm.toRingHom.comp (II155.i C))
      (aeval (R:=RatFunc C) (fun k => if ok k then (X k : MvPolynomial (Fin n) (RatFunc C)) else 0) p)
      ∈ S := by
  induction p using MvPolynomial.induction_on with
  | C a => simp only [aeval_C,algebraMap_eq,map_C]; apply hs
  | add p q hp hq => rw [map_add,map_add]; exact S.add_mem hp hq
  | mul_X p k h =>
    rw [map_mul,map_mul,aeval_X]
    apply S.mul_mem h
    split
    · rw [map_X]; exact hx k ‹_›
    · rw [map_zero]; exact S.zero_mem

include rep in
theorem stable (P : Alg g.columns C) (h : P ∈ baseRing g.columns (O C)) :
    pull r w P ∈ baseRing g.columns (O C) := by
  obtain ⟨Q,rfl⟩ := h
  induction Q using MvPolynomial.induction_on with
  | C z => simp only [AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,rename_C,pull,eval₂Hom_C]
           exact c_mem _ _ _
  | add p q hp hq => rw [map_add,map_add]; exact Subring.add_mem _ hp hq
  | mul_X p k hp =>
    rw [map_mul,map_mul]
    apply Subring.mul_mem _ hp
    simp only [AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,rename_X,pull,eval₂Hom_X']
    have e := masked w (r.coords k.val) (fun b => g.columns.order (g.columns.index b).1 = 0)
      (baseRing g.columns (O C)) (c_mem _ _) (x_mem _ _)
    rw [scalarRow g a gp r rep k.val k.property] at e
    exact e

variable [CharP C l]
include rep in
theorem transfer (co : Coherent w.a.pos a) (cop : Nat.Coprime q l) (test : tests C t)
    (gen : scalarGeneric g.columns w.world) (x : Fin g.columns.dim → E C)
    (dest : ∀ P : Alg g.columns C,
      eval₂Hom (inc C) (act (II155.rf C) r (w.a.τ ∘ x)) P = 0 ↔
      eval₂Hom (inc C) (point g.columns w.world) P = 0) :
    ∀ P : Alg g.columns C, eval₂Hom (inc C) (point g.columns w.world) P = 0 →
      eval₂Hom (inc C) x P = 0 := by
  obtain ⟨W,hW⟩ := weights g.columns
  let S := baseRing g.columns (O C)
  let Y : Der g.columns → Alg g.columns C := fun k => X k.val
  refine filtered S Y (fun k => W k.val) (pull r w) _ _ (generate _ _) (stable g a gp r rep w)
    ?_ ?_ ?_ ?_
  · intro P hP z
    rw [baseInject g.columns w.world gen P hP z,map_zero]
  · intro P z
    apply w.a.τ.injective
    rw [map_zero,pullEval,fixed g a gp r rep w co,z]
  · intro P
    rw [← map_eq_zero_iff w.a.τ w.a.τ.injective,pullEval,dest]
  intro k
  obtain ⟨u,hu,E⟩ := linear g a gp r rep cop test k.val k.property
  let f := w.σ.symm.toRingHom.comp (II155.i C)
  let ok := lower g.columns (g.columns.index k.val).1 (g.columns.index k.val).2.val
  let V := S ⊔ Subring.closure (Y '' {b | W b.val < W k.val})
  have sub : S ≤ V := le_sup_left
  refine ⟨MvPolynomial.C (f u),
    MvPolynomial.map f (aeval (R:=RatFunc C)
      (keep g.columns (g.columns.index k.val).1 (g.columns.index k.val).2.val C)
        (r.coords k.val)), c_mem _ _ _,?_,?_,?_⟩
  · rw [eval₂Hom_C]
    exact (map_ne_zero _).mpr ((map_ne_zero _).mpr hu)
  · apply masked w _ ok V (fun y => sub (c_mem _ _ _))
    intro b hb
    by_cases h : g.columns.order (g.columns.index b).1 = 0
    · exact sub (x_mem _ _ _ h)
    apply (show Subring.closure (Y '' {b | W b.val < W k.val}) ≤ V from le_sup_right)
    exact Subring.subset_closure ⟨⟨b,h⟩,hW k.val b hb,rfl⟩
  · unfold pull Y
    rw [eval₂Hom_X']
    conv_lhs => rw [E,map_add,map_mul,map_C,map_X]
