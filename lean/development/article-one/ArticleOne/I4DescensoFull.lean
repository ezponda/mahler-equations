import MahlerEquations.ArticleI.ExternalInputs
import ArticleOne.I4DescensoAtQ
namespace I4Descenso
open ArticleI ArticleI.Manuscript Plan Finset PowerSeries Filter
open scoped Classical
noncomputable section
variable {N B D budget R : ℕ} {S : Alphabet}

def Plan.positiveSeries (p : Plan N B D) (S : Alphabet) (Q : ℕ) (k : Fin N) : PS :=
  PowerSeries.mk fun n => ∑ s ∈ p.choices S Q n true k, coeff n (p.seed k s)

theorem Plan.truncPositive (p : Plan N B D) (S : Alphabet) (Q x w : ℕ) (k : Fin N) :
    Low x (p.part S Q (x+w) true k) (p.positiveSeries S Q k) := by
  intro n hn
  rw [part,positiveSeries,map_sum,coeff_mk]
  symm
  have sub : p.choices S Q n true k ⊆ p.choices S Q (x+w) true k :=
    filter_subset_filter _ (filter_subset_filter _ (range_mono (by omega)))
  apply sum_subset sub
  intro s hs notmem
  obtain ⟨mem,side⟩ := mem_filter.mp hs
  have gt : n < s := by
    by_contra! h
    exact notmem (mem_filter.mpr ⟨mem_filter.mpr
      ⟨mem_range.mpr (by omega),(mem_filter.mp mem).2⟩,side⟩)
  by_contra nz
  have ne : n ≠ 0 := by
    by_cases h : p.f k = 0
    · have := p.single k s n h nz; omega
    · simp only [seed,h,ite_false] at nz
      exact (periodicSupport nz).2
  exact gt.not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero ne) (p.supportSeed k s n nz))

theorem Plan.joinFilters (p : Plan N B D) (cat : Catalogue S budget R) (Q : ℕ) :
    p.J cat Q true * p.J cat Q false = ∏ k ∈ p.boxes, p.filt cat k := by
  have eq : p.boxesOn Q false = p.boxes.filter fun k => ¬ decide (Q ≤ p.H k ^ 2) = true := by
    ext; simp [boxesOn]
  rw [J,J,eq,boxesOn,prod_filter_mul_prod_filter_not]

theorem fullWindow [ExternalInput.Evertse] (S : Alphabet) (hs : PrimeSet S) (B D N : ℕ)
    (ρ C₀ : ℝ) (hp : 0 < ρ) (hc : 1 ≤ C₀) (tiny : (2*(D:ℝ)+5)*ρ < 1/2)
    (cat : Catalogue S budget R) :
    ∀ᶠ Q : ℕ in atTop, ∀ {u w cut : ℕ} {I J : Type} (A : Finset J)
      (p : J → Plan N B D) (v : J → Fin N → I) (c : J → ℚ)
      (base : Plan N B D) (plus Y : I → PS) (P : MP I),
      P = ∑ j ∈ A, c j • word (p j).seeds (v j) →
      (∀ j ∈ A, Geometry (p j) cat Q u w cut ρ C₀) →
      (∀ j ∈ A, (p j).boxes = base.boxes ∧ (p j).H = base.H) →
      (∀ j ∈ A, ∀ k ∈ (p j).seeds, (p j).series S k = Y (v j k) ∧
        (p j).positiveSeries S Q k = plus (v j k)) →
      Copies (u*Q) w ((∏ k ∈ base.boxes, base.filt cat k)*MvPolynomial.aeval Y P)
        (PowerSeries.C (coeff 0 (base.J cat Q false)) *
          MvPolynomial.aeval Y (Tx (u*Q) (base.J cat Q true) plus P)) := by
  filter_upwards [polynomialWindow S hs B D N ρ C₀ hp hc tiny cat] with Q step
  intro u w cut I J A p v c base plus Y P rep geo same input
  rw [← base.joinFilters cat Q]
  refine step A p v c _ _ plus Y P rep geo ?_ ?_
  · intro j hj
    simp [Plan.J,boxesOn,filt,(same j hj).1,(same j hj).2]
  · intro j hj k hk
    obtain ⟨e,h⟩ := input j hj k hk
    exact ⟨e,h ▸ (p j).truncPositive S Q (u*Q) w k⟩

end
end I4Descenso
