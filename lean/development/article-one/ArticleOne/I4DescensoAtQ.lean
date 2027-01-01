import ArticleOne.I4DescensoBind
namespace I4Descenso
open ArticleI ArticleI.Manuscript Real Finset Filter PowerSeries
open scoped Classical
noncomputable section

theorem smallUpper (S : Alphabet) (hs : PrimeSet S) (J : ℕ) (Q δ m : ℝ)
    (large : 1 < Q) (mp : 0 < m) (mesh : (S.card:ℝ)*m ≤ δ/4)
    (c : S → Fin J) (hc : c ∈ smallWindowCells S J m (1-δ+S.card*m)) :
    (index S (smallWindowExponents S Q m (fun p => (c p).val)):ℝ) ≤
      exp (∑ p : S, log p.val) * Q^(1-3*δ/4) := by
  have cap := (mem_filter.mp hc).2.2
  have logs := (smallWindowBox_logBounds S hs Q m large mp (fun p => (c p).val)).2
  have linear : 1-δ+(S.card:ℝ)*m ≤ 1-3*δ/4 := by linarith
  have h := exp_le_exp.mpr (logs.trans
    (add_le_add_left (mul_le_mul_of_nonneg_right (cap.trans linear) (log_pos large).le)
      (∑ p : S, log p.val)))
  rw [exp_log (by exact_mod_cast indexPos hs (smallWindowExponents S Q m (fun p => (c p).val))),
    exp_add, mul_comm, mul_comm (1-3*δ/4),← rpow_def_of_pos (zero_lt_one.trans large)] at h
  exact h

theorem actualAtQ (S : Alphabet) (hs : PrimeSet S) (J budget R : ℕ)
    (cat : Catalogue S budget R) (δ m : ℝ) (dp : 0 < δ) (mp : 0 < m)
    (mesh : (S.card:ℝ)*m ≤ δ/4) :
    ∀ᶠ Q : ℝ in atTop, ∀ a : S →₀ ℕ, Q = index S a →
      ∀ A ⊆ windowBoxPositions S J (fun _ : Unit => a) δ m, A.card ≤ R →
        let box := windowBoxSize S (J := J) (fun _ : Unit => a) Q δ m
        coeff (index S a) (∏ k ∈ A, W (cat.P (box k)) (box k)) = 0 := by
  filter_upwards [windowSmallBoxDeficient S hs (3*δ/4) (exp (∑ p : S, log p.val))
    (by positivity) (exp_pos _) R,eventually_gt_atTop (1:ℝ)] with Q deficient large
  intro a eq A sub count box
  apply filterAtQ hs cat a (windowPadding S Q δ) (windowNearEmbedding S J ())
    box A count (fun _ => rfl)
  · intro p h
    have mem : ((),p) ∈ (univ : Finset (Unit × S)).filter (fun j => 0 < a j.2) :=
      inr_mem_disjSum.mp (sub h)
    exact (mem_filter.mp mem).2
  · intro k _
    cases k with
    | inl c => exact indexPos hs _
    | inr j => exact nearWindowBox_pos S hs _ _ _
  · intro k hk outside
    cases k with
    | inl c =>
      have mem : c ∈ smallWindowCells S J m (1-δ+S.card*m) := inl_mem_disjSum.mp (sub hk)
      exact deficient a _ eq.le (smallUpper S hs J Q δ m large mp mesh c mem)
    | inr j => exact (outside ⟨j.2,by cases j; rfl⟩).elim
end
end I4Descenso
