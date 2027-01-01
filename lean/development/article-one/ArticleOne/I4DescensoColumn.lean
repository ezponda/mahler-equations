import ArticleOne.I4DescensoPair
namespace I4Descenso
open ArticleI ArticleI.Manuscript Finset Filter Real Mesh PowerSeries
open scoped Classical
noncomputable section
variable {S : Alphabet} {I : Type} {J D budget : ℕ} {ρ δ m η : ℝ}

theorem columnTrace (hs : PrimeSet S) (h : Parameters S.card D ρ δ m η)
    (cat : Catalogue S budget (boxes S J)) (L : Columns S I) (N K₀ F : ℕ) [NeZero N] :
    ∀ᶠ Q : ℕ in atTop, Q.primeFactors ⊆ S →
      ∀ (M : Mesh S J Q δ ρ m) (G : Nodes M cat I N K₀ F)
      (f : ℕ) [NeZero f] (i : (chosenSeeds f).I) (k : Fin (K₀+1)) (r : I)
      (R : RegularType L r N K₀ F), R.g ≤ f → L.order r+1 ≤ budget →
      SampleSum G i k (G.read L r) ((coeff 0 (M.filterSide cat true)*R.hit i k Q:ℚ):ℂ) := by
  filter_upwards [outerSum hs h cat L,mainOuter hs h J,
    pairTrace (I := I) (N := N) (K₀ := K₀) hs h cat F] with Q expand main aux
  intro sm M G f inst i k r R le cap
  have fp : 0 < L.f r := by rw [R.eq]; exact NeZero.pos _
  have mem := main sm M _ fp (L.supported r)
  let A : ℂ := ((coeff 0 (M.filterSide cat true)*R.hit i k Q:ℚ):ℂ)
  let X := fun s => ∑ n ∈ range (Q^2+1), pairSample G L r s n
  have eq : G.read L r = ∑ s ∈ outer M (L.f r), X s := by
    funext a j
    rw [Nodes.read,expand M _ (G.bounds a j).1 (G.bounds a j).2 _ fp.ne' cap]
    simp only [Rat.cast_sum,X,Finset.sum_apply,pairSample]
  rw [eq]
  have sum : (∑ s ∈ outer M (L.f r), if s = Q then A else 0) = A := by simp [mem]
  change SampleSum G i k _ A
  rw [← sum]
  apply sampleFinset
  intro s hs
  have val : (∑ n ∈ range (Q^2+1), if s = Q ∧ n = 0 then A else 0) =
      (if s = Q then A else 0) := by by_cases e : s = Q <;> simp [e]
  rw [← val]
  exact sampleFinset G i k _ (pairSample G L r s) _ (fun n _ => aux M G f i k L r R le s hs n)
end
end I4Descenso
