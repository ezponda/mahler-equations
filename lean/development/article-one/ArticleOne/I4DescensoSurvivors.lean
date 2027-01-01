import ArticleOne.I4DescensoDensity
namespace I4Descenso
open ArticleI ArticleI.Manuscript Finset Filter Real Mesh PowerSeries
open scoped Classical
noncomputable section
variable {S : Alphabet} {I : Type} {J D budget : ℕ} {ρ δ m η : ℝ}

theorem survivors (hs : PrimeSet S) (h : Parameters S.card D ρ δ m η)
    (cat : Catalogue S budget (boxes S J)) (f k F : ℕ) (fp : 0 < f) :
    ∀ᶠ Q : ℕ in atTop, ∀ M : Mesh S J Q δ ρ m, ∀ a : ℕ, a.Coprime f →
    ∃ u : Fin k → ℕ, StrictMono u ∧ ∀ j, (Q:ℝ)^ρ ≤ (u j:ℝ) ∧ (u j:ℝ) ≤ 2*(Q:ℝ)^ρ ∧
      u j ≡ a [MOD f] ∧ (∀ p ∈ S, ¬p ∣ u j) ∧
      (∀ (L : Columns S I) (i : I), L.f i = 0 →
        coeff (u j*Q) (M.filterSide cat true * M.plus L i) = 0) ∧
      ∀ n, coeff n (M.filterSide cat true) ≠ 0 → ∀ s ∈ Plan.allowed S (Q^2),
        u j*Q ≡ n [MOD s] → (↑(F*(s/s.gcd Q)):ℝ) ≤ (Q:ℝ)^δ := by
  let B := ((∏ p ∈ S, p^(boxes S J+1))*(budget+1)+1)^Fintype.card (Tag S J)
  let N := f * extraPrimeProduct S f
  obtain ⟨ep,em,md,_,_,_,rp⟩ := h.bounds
  have dp := (ep.trans em).trans md
  filter_upwards [widthCost S B N F dp,widthCost S B N (k+1) h.positive,
    tendsto_natCast_atTop_atTop.eventually (absorb (show ρ < 1 by linarith) 2),
    eventually_gt_atTop (0:ℕ)] with Q cost wide big qp
  intro M a unit
  obtain ⟨T,small,supp⟩ := shifts M cat qp
  obtain ⟨u,mono,read⟩ := cells S hs Q f k F qp fp (T ×ˢ Plan.allowed S (Q^2))
    (fun z hz => (mem_filter.mp (mem_product.mp hz).2).2.1) _ _
    ⟨cost T small,wide T small⟩ (by positivity) a unit
  refine ⟨u,mono,fun j => ?_⟩
  obtain ⟨low,high,res,prime,test⟩ := read j
  refine ⟨low,high,res,prime,?_,fun n nz s hs => (test (n,s)
    (mem_product.mpr ⟨supp _ nz,hs⟩)).2⟩
  intro L i e
  rw [rpow_one] at big
  exact discardE M cat L i e T supp (u j) (by exact_mod_cast high.trans big)
    (fun n hn s hs => (test (n,s) (mem_product.mpr ⟨hn,hs⟩)).1)
end
end I4Descenso
