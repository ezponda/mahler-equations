import Core.Return161
noncomputable section
namespace II162
open II105 II106 II107 II108 II150 II151 II153 Finset PowerSeries II154 II159 II157 II119 II161
open scoped Classical
variable {K L : Type} [Field K] [NormedField L]
    {l q m M J : ℕ} [hp : Fact l.Prime] [NormedAlgebra ℚ_[l] L]
    {j : K →+* L} {I : Type} {G : I → Type} {N : I → Set (K × K)}

theorem weights (s : Columns l j G) :
    ∃ w : Fin s.dim → ℕ, ∀ i k, II161.lower s (s.index i).1 (s.index i).2.val k → w k < w i := by
  let pred (i : Fin s.dim) := univ.filter (lower s (s.index i).1 (s.index i).2.val)
  refine ⟨fun i => (pred i).card,?_⟩
  intro i k hk
  apply card_lt_card
  constructor
  · intro b hb
    simp only [pred,mem_filter,mem_univ,true_and,lower] at hb ⊢
    unfold lower at hk
    dsimp only at hk
    omega
  · intro he
    have H := he (show k ∈ pred i from mem_filter.mpr ⟨mem_univ _,hk⟩)
    simp [pred,lower] at H

variable [CharZero K] {t : Data l q I G} {u : Fin m → Index q G N}
    {T : Tags N G} {d : Pair l j T J}
    {C : Type} [Field C] [Algebra (ZMod l) C] [CharP C l]

theorem linear (g : Grid t j u M J) (a : Model t d) (gp : g.par = a.par)
    (r : II156.LocalRows C g.columns.dim) (rep : Represents g a gp r)
    (cop : Nat.Coprime q l) (test : II106.tests C t) (k : Fin g.columns.dim)
    (h : g.columns.order (g.columns.index k).1 ≠ 0) :
    ∃ u : RatFunc C, u ≠ 0 ∧ r.coords k = MvPolynomial.C u * MvPolynomial.X k +
      MvPolynomial.aeval (R:=RatFunc C)
        (II161.keep g.columns (g.columns.index k).1 (g.columns.index k).2.val C) (r.coords k) := by
  let b := g.columns.index k
  let i := b.1
  let n := b.2.val
  let c := (g.columns.block i).1
  have nz := (mul_ne_zero_iff.mp (test.1 c)).1
  have A := wt_ne C _ _ (g.columns.pos i) (mul_ne_zero_iff.mp nz).1
  have ne : (q : RatFunc C) ≠ 0 := by
    rw [Ne,CharP.cast_eq_zero_iff (RatFunc C) l]
    exact hp.out.coprime_iff_not_dvd.mp cop.symm
  let w := (wt C (g.columns.site i) (t.A c) * (q : RatFunc C)^g.columns.order i)^(l^n)
  have nw : w ≠ 0 := pow_ne_zero _ (mul_ne_zero A (pow_ne_zero _ ne))
  refine ⟨w,nw,?_⟩
  have E : cell g.columns i n C = Xs g.columns C k := by
    unfold cell vec
    rw [WittVector.coeff_mk,dite_eq_left b.2.isLt]
    change Xs _ _ (g.columns.index.symm (g.columns.index k)) = _
    rw [Equiv.symm_apply_apply]
  have H := isolate g a gp i n C r rep b.2.isLt
  dsimp only at H
  have ke : g.columns.index.symm ⟨i,⟨n,b.2.isLt⟩⟩ = k := g.columns.index.symm_apply_apply k
  change g.columns.order i ≠ 0 at h
  rw [shortSum,farSum,ite_eq_right h,add_zero,E,ke] at H
  exact sub_eq_iff_eq_add.mp H

end II162
