import MahlerEquations.ArticleI.ExternalInputs
import ArticleOne.I4DescensoPositive
namespace I4Descenso
open ArticleI ArticleI.Manuscript Real Filter Finset PowerSeries Mesh
open scoped Classical
noncomputable section
variable {S : Alphabet} {D J budget : ℕ} {ρ δ m η : ℝ}

theorem lowerTerm [ExternalInput.Evertse] (hs : PrimeSet S) (B C : ℕ) (cp : 1 ≤ C) (dp : 0 < δ) :
    ∀ᶠ Q : ℕ in atTop, Q.primeFactors ⊆ S →
      ∀ {I : Type} (A : Finset I) (y : I → ℕ) (s : ℕ), 0 < s → s.primeFactors ⊆ S →
      A.card ≤ B → (∀ i ∈ A, outsideBandMass S (y i) ≤ C) →
      (∑ i ∈ A, y i) + s = Q → ∀ i ∈ A, y i ≠ 0 → (Q:ℝ) ≤ (Q:ℝ)^(δ/2)*y i := by
  filter_upwards [positiveBlock S hs (B+1) C cp δ dp] with Q step
  intro sm I A y s sp ss len costs eq i hi ne
  let t := A.filter fun j => y j ≠ 0
  let emb : I ↪ Option I := ⟨some,fun _ _ => Option.some.inj⟩
  let z := fun o : Option I => o.elim s y
  have nd : none ∉ t.map emb := by simp [emb]
  have sub : t ⊆ A := filter_subset _ _
  have mem : emb i ∈ insert none (t.map emb) :=
    mem_insert_of_mem (mem_map_of_mem emb (mem_filter.mpr ⟨hi,ne⟩))
  apply step sm _ z _ _ _ _ _ mem
  · rw [card_insert_of_notMem nd,card_map]
    exact Nat.add_le_add_right ((card_le_card sub).trans len) _
  · intro j hj
    rcases mem_insert.mp hj with rfl|h
    · exact sp
    obtain ⟨k,hk,rfl⟩ := mem_map.mp h
    exact Nat.pos_of_ne_zero (mem_filter.mp hk).2
  · intro j hj
    rcases mem_insert.mp hj with rfl|h
    · exact (unitMass sp ss).le.trans cp
    obtain ⟨k,hk,rfl⟩ := mem_map.mp h
    exact costs k (sub hk)
  · rw [sum_insert nd,sum_map,add_comm]
    change (∑ k ∈ t, y k)+s = Q
    rw [sum_subset sub (fun k hk no => by
      by_contra h
      exact no (mem_filter.mpr ⟨hk,h⟩)),eq]

theorem isolate [ExternalInput.Evertse] (hs : PrimeSet S) (h : Parameters S.card D ρ δ m η)
    (cat : Catalogue S budget (boxes S J)) :
    ∀ᶠ Q : ℕ in atTop, Q.primeFactors ⊆ S → ∀ M : Mesh S J Q δ ρ m,
      ∀ n s : ℕ, n+s = Q → 0 < s → s.primeFactors ⊆ S →
      coeff n (M.filterSide cat true) ≠ 0 → n = 0 := by
  obtain ⟨ep,em,md,_,_,_,_⟩ := h.bounds
  have mp := ep.trans em
  have dp := mp.trans md
  have many := h.many
  have lp : 0 < (S.card:ℝ) := by exact_mod_cast (show 0 < S.card by omega)
  have sm : (S.card:ℝ)*m ≤ δ/4 := by rw [h.mesh]; apply le_of_eq; field_simp
  let C₀ := (∏ q ∈ S, q^(boxes S J+1))*(budget+1)+1
  let E := ((S.card-1:ℕ):ℝ)*δ
  have epos : 0 < E := mul_pos (by exact_mod_cast (show 0 < S.card-1 by omega)) dp
  let K₀ := exp (∑ p : S, log p.val)
  filter_upwards [lowerTerm hs (boxes S J) C₀ (by unfold C₀; omega) dp,
    tendsto_natCast_atTop_atTop.eventually ((tendsto_rpow_atTop epos).eventually_ge_atTop
      (∑ p : S, (p.val:ℝ))),
    tendsto_natCast_atTop_atTop.eventually (absorb (show δ/2+(1-3*δ/4) < 1-δ/8 by linarith)
      ((C₀:ℝ)*K₀)),eventually_gt_atTop (1:ℕ)] with Q lower near small large
  intro smooth M n s balance sp ss nz
  let A := M.A.filter (fun j => decide (Q ≤ M.H j ^ 2) = true)
  have sub : A ⊆ M.A := filter_subset _ _
  have q : 1 < (Q:ℝ) := by exact_mod_cast large
  obtain ⟨y,sum,good⟩ := extract A _ n nz
  have cap (j) (hj : j ∈ A) : y j ≤ C₀*M.H j ∧ outsideBandMass S (y j) ≤ C₀ := by
    have Hpos : 0 < M.H j := by
      exact_mod_cast (show (0:ℝ) < M.H j from lt_of_lt_of_le (by positivity) (M.high j (sub hj)))
    obtain ⟨dvd,le⟩ := Wsupport (good j hj)
    have deg := (cat.good _ Hpos).2.1
    have b : y j ≤ C₀*M.H j := le.trans (Nat.mul_le_mul_right _ (deg.trans (Nat.le_succ _)))
    refine ⟨b,?_⟩
    by_cases zero : y j = 0
    · simp [zero,outsideBandMass,C₀]
    let t := y j / M.H j
    have e : t*M.H j = y j := Nat.div_mul_cancel dvd
    have tp : 0 < t := Nat.pos_of_mul_pos_right (show 0 < t*M.H j by rw [e]; omega)
    rw [← e,windowOutsideMassMultiply S tp Hpos (M.supported j (sub hj))]
    exact (windowOutsideMassLe S tp).trans (Nat.le_of_mul_le_mul_right (e.le.trans b) Hpos)
  have big := lower smooth A y s sp ss ((card_le_card sub).trans M.bound)
    (fun j hj => (cap j hj).2) (sum ▸ balance : (∑ j ∈ A, y j)+s = Q)
  rw [← sum]
  apply sum_eq_zero
  intro j hj
  by_contra ne
  have pos := sub hj
  rw [M.positions] at pos
  have le := (cap j hj).1
  have high := big j hj ne
  have hd : M.H j ≤ y j := Nat.le_of_dvd (Nat.pos_of_ne_zero ne) (Wsupport (good j hj)).1
  have upper := (single_le_sum (f := y) (fun _ _ => Nat.zero_le _) hj).trans_eq sum
  cases j with
  | inl c =>
    have ub : (M.H (.inl c):ℝ) ≤ K₀*(Q:ℝ)^(1-3*δ/4) := by
      rw [M.heights]
      exact smallUpper S hs J Q δ m q mp sm c (inl_mem_disjSum.mp pos)
    have endp := (rpow_lt_rpow_of_exponent_lt q (show 1-δ/8 < 1 by linarith)).trans_eq (rpow_one (Q:ℝ))
    apply endp.not_ge
    refine high.trans (le_trans ?_ small)
    rw [rpow_add (by positivity)]
    have b := (Nat.cast_le (α := ℝ)).mpr le
    rw [Nat.cast_mul] at b
    exact (mul_le_mul_of_nonneg_left (b.trans (mul_le_mul_of_nonneg_left ub (by positivity)))
      (by positivity : 0 ≤ (Q:ℝ)^(δ/2))).trans_eq (by ring)
  | inr j =>
    have present : 0 < M.a j.2 := (mem_filter.mp (inr_mem_disjSum.mp pos)).2
    have lo := (windowNearBox_powerBounds S hs Q δ q dp M.a j.2 present).1
    rw [← M.eq] at lo
    have pp : 0 < (j.2.val:ℝ) := by exact_mod_cast (hs _ j.2.property).pos
    have pl : (j.2.val:ℝ) ≤ (Q:ℝ)^E :=
      (single_le_sum (fun p _ => Nat.cast_nonneg _) (mem_univ j.2)).trans near
    have sz : (Q:ℝ) ≤ M.H (.inr j) := by
      rw [M.heights]
      apply le_trans _ lo
      rw [div_mul_eq_mul_div,le_div_iff₀ pp]
      exact mul_le_mul_of_nonneg_left pl (by positivity)
    have : Q ≤ M.H (.inr j) := by exact_mod_cast sz
    omega
end
end I4Descenso
