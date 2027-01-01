import Core.Return161
noncomputable section
namespace II162
open II106 II150 II153 II154 II156 II159 II161 MvPolynomial
open scoped Classical
variable {K L : Type} [Field K] [CharZero K] [NormedField L]
    {l q m M J : ℕ} [hp : Fact l.Prime] [NormedAlgebra ℚ_[l] L]
    {j : K →+* L} {I : Type} {G : I → Type} {N : I → Set (K × K)}
    {t : Data l q I G} {u : Fin m → Index q G N}
    {T : Tags N G} {d : Pair l j T J} {C : Type} [Field C] [Algebra (ZMod l) C]

theorem wire_le (g : Grid t j u M J) (a : Model t d) (gp : g.par = a.par)
    (i : Fin g.columns.count) (e : Inputs d g i) :
    g.columns.order (wire g a gp i e) ≤ g.columns.order i := by
  unfold wire
  by_cases h : (if e.1.val = 1 ∨ e.1.val = l then 0 else 1) < g.columns.len i
  · rw [dite_eq_left h]
    have H := Classical.choose_spec (locate g a gp i e.1 e.2.1 _ (earlier e) h)
    exact H.2.2.1.le.trans (earlier e)
  rw [dite_eq_right h]

omit [CharZero K] in
private theorem eqRun {s : Columns l j G} {i : Fin s.count} {A : Type} [CommRing A]
    (r : Row l j s i) (f : PowerSeries (II119.base l j) →+* WittVector l A)
    (y z : Fin s.dim → A) (hv : ∀ e, vec s y (r.wire e) = vec s z (r.wire e)) :
    r.run f y = r.run f z := by
  simp only [Row.run,hv]

theorem scalarRow (g : Grid t j u M J) (a : Model t d) (gp : g.par = a.par)
    (r : LocalRows C g.columns.dim) (rep : Represents g a gp r)
    (k : Fin g.columns.dim) (h : g.columns.order (g.columns.index k).1 = 0) :
    MvPolynomial.aeval (R:=RatFunc C) (fun b => if g.columns.order (g.columns.index b).1 = 0
      then (MvPolynomial.X b : MvPolynomial (Fin g.columns.dim) (RatFunc C)) else 0)
      (r.coords k) = r.coords k := by
  let i := (g.columns.index k).1
  let y (b : Fin g.columns.dim) := if g.columns.order (g.columns.index b).1 = 0
      then (MvPolynomial.X b : MvPolynomial (Fin g.columns.dim) (RatFunc C)) else 0
  let φ := MvPolynomial.map (σ:=Fin g.columns.dim) (II155.rf C)
  have he : φ.comp (algebraMap (RatFunc C) (MvPolynomial (Fin g.columns.dim) (RatFunc C))) =
      MvPolynomial.C.comp (II155.rf C) := by
    ext x
    simp [φ]
  have hv (e : Inputs d g i) :
      vec g.columns (fun b => φ (y b)) (wire g a gp i e) =
      vec g.columns (fun b => φ (X b)) (wire g a gp i e) := by
    have ho := Nat.eq_zero_of_le_zero ((wire_le g a gp i e).trans h.le)
    ext n
    simp only [vec,WittVector.coeff_mk]
    split
    · simp [y,ho]
    · rfl
  have id : aeval (R:=RatFunc C) (X : Fin g.columns.dim → MvPolynomial _ (RatFunc C)) =
      AlgHom.id (RatFunc C) _ := by ext; simp
  apply MvPolynomial.map_injective _ (II155.rf C).injective
  change φ (aeval (R:=RatFunc C) y (r.coords k)) = φ _
  conv => rhs; rw [← show aeval (R:=RatFunc C) X (r.coords k) = r.coords k by rw [id]; rfl]
  rw [MvPolynomial.map_aeval,MvPolynomial.map_aeval,he]
  unfold LocalRows.coords
  rw [bridge _ _ _ _ (r.good k) (rep k),bridge _ _ _ _ (r.good k) (rep k)]
  exact congrArg (fun w : WittVector l (MvPolynomial (Fin g.columns.dim) (II155.E C)) =>
    w.coeff (g.columns.index k).2.val) (eqRun (circuit g a gp i) _ _ _ hv)
end II162
