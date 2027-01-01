import ArticleOne.I4DescensoSigned
namespace I4Descenso
open ArticleI ArticleI.Manuscript Finset Real
noncomputable section

/-- Single target, with the printed mesh δ/(4l), independent of
the multiple u and of the choice of contributing copies. -/
theorem oneCover (S : Alphabet) (hs : PrimeSet S) (many : 2 ≤ S.card)
    (δ : ℝ) (dp : 0 < δ) :
    let m := δ/(4*S.card)
    ∃ J : ℕ, ∀ a : S →₀ ℕ, let Q : ℝ := index S a
      1 < Q →
      let A := windowBoxPositions S J (fun _ : Unit => a) δ m
      let H := windowBoxSize S (J := J) (fun _ : Unit => a) Q δ m
      A.card ≤ J^S.card + S.card ∧
      (∀ j ∈ A, 0 < H j ∧ (H j).primeFactors ⊆ S) ∧
      ∀ r : ℕ, 0 < r → r.primeFactors ⊆ S →
        ((r:ℝ) ≤ Q^(1-δ) → ∃ j ∈ A, r ∣ H j ∧
          (H j:ℝ) ≤ r*(exp (∑ p : S, log p.val)*Q^(δ/4))) ∧
        ((∀ j ∈ A, ¬r ∣ H j) → Q^(1-δ) < r ∧
          (index S a ∣ r ∨ Q^δ < (↑(r / r.gcd (index S a)):ℝ))) := by
  intro m
  have sp : 0 < (S.card:ℝ) := by exact_mod_cast (show 0 < S.card by omega)
  have mp : 0 < m := by unfold m; positivity
  have sm : (S.card:ℝ)*m = δ/4 := by unfold m; field_simp
  obtain ⟨J,hJ⟩ := exists_nat_gt ((1-δ+m)/m)
  refine ⟨J,?_⟩
  intro a Q large A H
  have qp : 0 < Q := by linarith
  refine ⟨by simpa [A] using windowBoxPositions_bound S J (fun _ : Unit => a) δ m,?_,?_⟩
  · intro j _
    cases j with
    | inl c => exact ⟨indexPos hs _,smoothIndexPrimeFactors S hs _⟩
    | inr p => exact ⟨nearWindowBox_pos S hs _ _ _,smoothIndexPrimeFactors S hs _⟩
  intro r rp smooth
  have low (hr : (r:ℝ) ≤ Q^(1-δ)) :
      ∃ j ∈ A, r ∣ H j ∧ (H j:ℝ) ≤ r*(exp (∑ p : S, log p.val)*Q^(δ/4)) := by
    obtain ⟨b,hb⟩ := indexCovers hs rp smooth
    have logr : log (index S b) ≤ (1-δ)*log Q := by
      rw [← log_rpow qp,hb]
      exact log_le_log (by exact_mod_cast rp) hr
    obtain ⟨c,hc,_,div,ratio⟩ := smallWindowCell_coverWithRatio S hs Q m (1-δ) J
      large mp ((div_lt_iff₀ mp).mp hJ) b logr
    refine ⟨.inl c,by simp [A,windowBoxPositions,hc],?_,?_⟩
    · simpa [H,windowBoxSize,hb] using div
    · rw [hb,sm] at ratio
      exact ratio
  refine ⟨low,?_⟩
  intro out
  constructor
  · by_contra! h
    obtain ⟨j,hj,d,_⟩ := low h
    exact out j hj d
  by_contra! h
  have pad (p : S) : ⌊Q^δ⌋₊ < p.val^(windowPadding S Q δ p+1) := by
    have e := (windowPadding_spec S hs Q δ (δ/log 2) large dp
      (by positivity) (div_mul_cancel₀ _ (log_pos (by norm_num : (1:ℝ) < 2)).ne').symm.le p).2.2
    exact_mod_cast (Nat.floor_le (Real.rpow_nonneg qp.le δ)).trans_lt e
  obtain ⟨p,hp,d⟩ := nearWindowBox_covers S hs a _ r _ rp smooth pad (Nat.le_floor h.2) h.1
  exact out (.inr ((),p)) (by simp [A,windowBoxPositions,hp]) d

end
end I4Descenso
