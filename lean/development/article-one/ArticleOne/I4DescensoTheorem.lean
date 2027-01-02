import MahlerEquations.ArticleI.ExternalInputs
import ArticleOne.I4DescensoTable
namespace I4Descenso
open ArticleI ArticleI.Manuscript Finset PowerSeries Filter Mesh
open scoped Classical
noncomputable section
variable {S : Alphabet} {I : Type} [Fintype I] [Nonempty I]
  {J Q D budget R : ℕ} {ρ δ m η : ℝ}

def Mesh.filterSide (M : Mesh S J Q δ ρ m) (cat : Catalogue S budget R) (b : Bool) :=
  ∏ j ∈ M.A.filter (fun j => decide (Q ≤ M.H j ^ 2) = b), W (cat.P (M.H j)) (M.H j)

def Mesh.base (M : Mesh S J Q δ ρ m) (L : Columns S I) (D : ℕ) :=
  M.raw L (D := D) ∅ (empty_subset _) (fun _ => Classical.arbitrary I)

omit [Fintype I] in
theorem Mesh.readFilter (M : Mesh S J Q δ ρ m) (L : Columns S I) (D : ℕ)
    (cat : Catalogue S budget R) (b : Bool) :
    (M.base L D).J cat Q b = M.filterSide cat b := by
  change (∏ k ∈ (M.A.map (tag S J D)).filter (fun k => decide (Q ≤ M.height D k ^ 2) = b),
    W (cat.P (M.height D k)) (M.height D k)) = _
  rw [filter_map,prod_map]
  simp only [Function.comp_def,Mesh.read,Mesh.filterSide]

theorem Mesh.zeroAt (hs : PrimeSet S) (h : Parameters S.card D ρ δ m η)
    (J : ℕ) (cat : Catalogue S budget (boxes S J)) :
    ∀ᶠ Q : ℕ in atTop, ∀ M : Mesh S J Q δ ρ m, coeff Q (M.filterSide cat true) = 0 := by
  have lp : 0 < (S.card:ℝ) := by exact_mod_cast (show 0 < S.card by have := h.many; omega)
  obtain ⟨ep,em,md,_⟩ := h.bounds
  have mp := ep.trans em
  have sm : (S.card:ℝ)*m ≤ δ/4 := by rw [h.mesh]; apply le_of_eq; field_simp
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (actualAtQ S hs J budget _ cat δ m (mp.trans md) mp sm)] with Q z
  intro M
  let A := M.A.filter (fun j => decide (Q ≤ M.H j ^ 2) = true)
  have sub : A ⊆ M.A := filter_subset _ _
  have mem := sub.trans M.positions.le
  have e := z M.a (by rw [← M.eq]) A mem ((card_le_card sub).trans M.bound)
  dsimp only at e
  rw [← M.heights,← M.eq] at e
  exact e

def Columns.poles (L : Columns S I) (D : ℕ) :=
  D * univ.sup (fun i => L.order i + 1)

theorem printedWindow [ExternalInput.Evertse] (hs : PrimeSet S) (h : Parameters S.card D ρ δ m η)
    (dp : 0 < D) (L : Columns S I) :
    ∃ (J : ℕ) (cat : Catalogue S (L.poles D) (boxes S J)),
      ∀ᶠ Q : ℕ in atTop, Q.primeFactors ⊆ S →
      ∃ M : Mesh S J Q δ ρ m, coeff Q (M.filterSide cat true) = 0 ∧
        ∀ u : ℕ, 0 < u → (u:ℝ) ≤ 2*(Q:ℝ)^ρ →
        ∀ P : MP I, P.totalDegree ≤ D →
        Copies (u*Q) (widthAt η Q)
          ((M.filterSide cat true*M.filterSide cat false)*MvPolynomial.aeval (input L) P)
          (PowerSeries.C (coeff 0 (M.filterSide cat false)) *
            MvPolynomial.aeval (input L) (Tx (u*Q) (M.filterSide cat true) (M.plus L) P)) := by
  obtain ⟨J,mesh⟩ := meshes hs h
  obtain ⟨cat⟩ := catalogue S hs (L.poles D) (boxes S J)
  refine ⟨J,cat,?_⟩
  let C₀ := (↑((∏ q ∈ S, q^(boxes S J+1))*(L.poles D+1)):ℝ)+2
  let F : ℝ := ↑(univ.sup L.f)
  have cp : 2 ≤ C₀ := by unfold C₀; exact le_add_of_nonneg_left (Nat.cast_nonneg _)
  have ord (i) : L.order i + 1 ≤ L.poles D / D := by
    unfold Columns.poles
    rw [Nat.mul_div_cancel_left _ dp]
    exact le_sup (f := fun i => L.order i + 1) (mem_univ i)
  have cond (i) : (L.f i:ℝ) ≤ F := Nat.cast_le.mpr (le_sup (mem_univ i))
  have win := fullWindow S hs (boxes S J) D (Mesh.size S J D) ρ C₀ h.positive
    (by linarith) h.bounds.2.2.2.2.2.1 cat
  filter_upwards [mesh,Mesh.zeroAt hs h J cat,uniform h C₀ F cp,win] with Q build zero scale step
  intro sm
  obtain ⟨M⟩ := build sm
  refine ⟨M,zero M,?_⟩
  intro u up hu P deg
  obtain ⟨t,v,sub,rep⟩ := words (copySlot S J D) P deg
  let p := fun a => (M.table L (t a) (sub a) (v a)).bind
  have result := step (u := u) (w := widthAt η Q) (cut := cutAt ρ Q)
    P.support p v (fun a => P.coeff a) (M.base L D) (M.plus L) (input L) P rep
    (fun j _ => M.geometry L (t j) cat scale cp sm
      (by unfold C₀; linarith) ord cond u up hu (sub j) (v j))
    (fun _ _ => ⟨rfl,rfl⟩) (fun j _ => M.agree L (t j) (sub j) (v j))
  rw [← Plan.joinFilters (M.base L D) cat Q,M.readFilter,M.readFilter] at result
  exact result

end
end I4Descenso
