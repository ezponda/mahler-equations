import Core.Return168
noncomputable section
namespace II169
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

omit [CharZero K] in
theorem vecSupport {A : Type} [CommRing A] (s : Columns l j G)
    (b : Fin s.count) (hb : s.order b = 0) (x y : Fin s.dim → A)
    (h : ∀ i : Scalar s, x i.val = y i.val) : vec s x b = vec s y b := by
  ext n
  simp only [vec,WittVector.coeff_mk]
  split
  · next hn =>
    exact h ⟨s.index.symm ⟨b,⟨n,hn⟩⟩,by rw [Equiv.apply_symm_apply]; exact hb⟩
  · rfl

omit [CharZero K] in
theorem plusSupport {A : Type} [CommRing A] (s : Columns l j G)
    (k : Fin s.dim) (hk : s.order (s.index k).1 = 0) (x y z t : Fin s.dim → A)
    (hx : ∀ i : Scalar s, x i.val = y i.val) (hz : ∀ i : Scalar s, z i.val = t i.val) :
    plus s x z k = plus s y t k := by
  simp only [plus,vecSupport s _ hk x y hx,vecSupport s _ hk z t hz]

variable (g : Grid t j u M J) (a : Model t d) (gp : g.par = a.par)
    (r : LocalRows C g.columns.dim) (rep : Represents g a gp r)

theorem wireZero (b : Fin g.columns.count) (hb : g.columns.order b = 0)
    (e : Inputs d g b) : g.columns.order (wire g a gp b e) = 0 := by
  unfold wire
  by_cases h : (if e.1.val = 1 ∨ e.1.val = l then 0 else 1) < g.columns.len b
  · rw [dite_eq_left h]
    have H := Classical.choose_spec (locate g a gp b e.1 e.2.1 _ (earlier e) h)
    exact H.2.2.1.trans (Nat.eq_zero_of_le_zero ((earlier e).trans_eq hb))
  · rw [dite_eq_right h,hb]

include rep in
theorem supportE (k : Fin g.columns.dim) (hk : g.columns.order (g.columns.index k).1 = 0)
    (x y : Fin g.columns.dim → E C) (h : ∀ i : Scalar g.columns, x i.val = y i.val) :
    act (II155.rf C) r x k = act (II155.rf C) r y k := by
  let b := (g.columns.index k).1
  let n := (g.columns.index k).2
  have v (e : (circuit g a gp b).A) :
      vec g.columns x ((circuit g a gp b).wire e) = vec g.columns y ((circuit g a gp b).wire e) :=
    vecSupport _ _ (wireZero g a gp b hk e) x y h
  have er : (circuit g a gp b).run (coeffLift l j C) x =
      (circuit g a gp b).run (coeffLift l j C) y := by
    simp only [Row.run,v]
  have T := truncAct g a gp r rep x b
  rw [er,← truncAct g a gp r rep] at T
  have D := congrArg (TruncatedWittVector.coeff n) T
  rw [WittVector.coeff_truncate,WittVector.coeff_truncate,vec,vec,WittVector.coeff_mk,
    WittVector.coeff_mk,dite_eq_left n.isLt,dite_eq_left n.isLt] at D
  have e : g.columns.index.symm ⟨b,⟨n.val,n.isLt⟩⟩ = k := g.columns.index.symm_apply_apply k
  rwa [e] at D

include rep in
theorem support (_w : Setup C q) (k : Fin g.columns.dim)
    (hk : g.columns.order (g.columns.index k).1 = 0)
    (x y : Fin g.columns.dim → O C) (h : ∀ i : Scalar g.columns, x i.val = y i.val) :
    act (II155.i C) r x k = act (II155.i C) r y k := by
  apply (II155.inc C).injective
  change (II155.inc C ∘ act (II155.i C) r x) k = (II155.inc C ∘ act (II155.i C) r y) k
  rw [mapAct,mapAct]
  exact supportE g a gp r rep k hk _ _ (fun i => congrArg (II155.inc C) (h i))

end II169
