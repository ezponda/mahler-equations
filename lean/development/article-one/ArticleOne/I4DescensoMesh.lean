import ArticleOne.I4DescensoFull
import ArticleOne.I4DescensoUniform
namespace I4Descenso
open ArticleI ArticleI.Manuscript Real Filter Finset
noncomputable section
variable {S : Alphabet} {D : ℕ} {ρ δ m η : ℝ}

theorem meshBoxes (hs : PrimeSet S) (h : Parameters S.card D ρ δ m η) (J : ℕ) :
    ∀ᶠ Q : ℝ in atTop, ∀ a : S →₀ ℕ, Q = index S a →
    ∀ j ∈ windowBoxPositions S J (fun _ : Unit => a) δ m,
      let H := windowBoxSize S (J := J) (fun _ : Unit => a) Q δ m j
      Q^m ≤ H ∧ (H:ℝ) ≤ Q^ρ*Q^(1-δ) := by
  obtain ⟨ep,em,md,ld,dr,_,rp⟩ := h.bounds
  have mp := ep.trans em
  have dp := mp.trans md
  have many := h.many
  have lp : 0 < (S.card:ℝ) := by exact_mod_cast (show 0 < S.card by omega)
  have sm : (S.card:ℝ)*m ≤ δ/4 := by rw [h.mesh]; apply le_of_eq; field_simp
  let E := ((S.card-1:ℕ):ℝ)*δ
  have epos : 0 < E := mul_pos (by exact_mod_cast (show 0 < S.card-1 by omega)) dp
  have elt : 1+E < ρ+(1-δ) := by
    unfold E
    rw [Nat.cast_sub (by omega : 1 ≤ S.card),Nat.cast_one]
    linarith
  filter_upwards [absorb (show 1-3*δ/4 < ρ+(1-δ) by linarith) (exp (∑ p : S, log p.val)),
    absorb elt (∏ p : S, (p.val:ℝ)),(tendsto_rpow_atTop epos).eventually_ge_atTop (∑ p : S, (p.val:ℝ)),
    eventually_gt_atTop (1:ℝ)] with Q sc nc low large
  intro a eq j hj H
  have qp : 0 < Q := by linarith
  rw [← rpow_add qp]
  cases j with
  | inl c =>
    have mem : c ∈ smallWindowCells S J m (1-δ+S.card*m) := inl_mem_disjSum.mp hj
    refine ⟨?_,(smallUpper S hs J Q δ m large mp sm c mem).trans sc⟩
    obtain ⟨p,hp⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
    let i : S := ⟨p,hp⟩
    have one : (1:ℝ) ≤ (c i).val := by exact_mod_cast (mem_filter.mp mem).2.1 i
    have ml : m ≤ ∑ j : S, ((c j).val:ℝ)*m :=
      (le_mul_of_one_le_left mp.le one).trans (single_le_sum
        (fun j _ => mul_nonneg (Nat.cast_nonneg (c j).val) mp.le) (mem_univ i))
    have logH := (mul_le_mul_of_nonneg_right ml (log_pos large).le).trans
      (smallWindowBox_logBounds S hs Q m large mp (fun p => (c p).val)).1
    have e := exp_le_exp.mpr logH
    rw [exp_log (by exact_mod_cast indexPos hs (smallWindowExponents S Q m (fun p => (c p).val))),
      mul_comm,← rpow_def_of_pos qp] at e
    exact e
  | inr j =>
    have mem : 0 < a j.2 := (mem_filter.mp (inr_mem_disjSum.mp hj)).2
    obtain ⟨lo,hi⟩ := windowNearBox_powerBounds S hs Q δ large dp a j.2 mem
    rw [← eq] at lo hi
    have pp : 0 < (j.2.val:ℝ) := by exact_mod_cast (hs _ j.2.property).pos
    have pl : (j.2.val:ℝ) ≤ Q^E :=
      (single_le_sum (fun p _ => Nat.cast_nonneg _) (mem_univ j.2)).trans low
    refine ⟨?_,hi.trans ?_⟩
    · have hq : Q^m ≤ Q := (rpow_le_rpow_of_exponent_le large.le
        (show m ≤ 1 by linarith)).trans_eq (rpow_one Q)
      exact hq.trans (le_trans (by
        rw [div_mul_eq_mul_div,le_div_iff₀ pp]
        exact mul_le_mul_of_nonneg_left pl qp.le) lo)
    · rw [rpow_add qp,rpow_one] at nc
      exact le_trans (le_of_eq (by ring)) nc

abbrev Tag (S : Alphabet) (J : ℕ) := WindowBoxTag S J Unit

structure Mesh (S : Alphabet) (J Q : ℕ) (δ ρ m : ℝ) where
  a : S →₀ ℕ
  eq : Q = index S a
  A : Finset (Tag S J)
  H : Tag S J → ℕ
  positions : A = windowBoxPositions S J (fun _ : Unit => a) δ m
  heights : H = windowBoxSize S (J := J) (fun _ : Unit => a) Q δ m
  bound : A.card ≤ J^S.card + S.card
  supported : ∀ j ∈ A, (H j).primeFactors ⊆ S
  high : ∀ j ∈ A, (Q:ℝ)^m ≤ H j
  owner : ℕ → Option (Tag S J)
  spec : ∀ r : ℕ, 0 < r → r.primeFactors ⊆ S →
    match owner r with
    | some j => j ∈ A ∧ r ∣ H j ∧ (H j:ℝ) ≤ (Q:ℝ)^ρ*r
    | none => (∀ j ∈ A, ¬r ∣ H j) ∧ (Q:ℝ)^(1-δ) < r

theorem meshes (hs : PrimeSet S) (h : Parameters S.card D ρ δ m η) :
    ∃ J : ℕ, ∀ᶠ Q : ℕ in atTop, Q.primeFactors ⊆ S →
      Nonempty (Mesh S J Q δ ρ m) := by
  obtain ⟨ep,em,md,_,dr,_,_⟩ := h.bounds
  have dp := (ep.trans em).trans md
  have cov := oneCover S hs h.many δ dp
  dsimp only at cov
  rw [← h.mesh] at cov
  obtain ⟨J,cov⟩ := cov
  refine ⟨J,?_⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (meshBoxes hs h J),
    tendsto_natCast_atTop_atTop.eventually (absorb (show δ/4 < ρ by linarith)
      (exp (∑ p : S, log p.val))),eventually_gt_atTop (1:ℕ)] with Q bounds cost large
  intro sm
  obtain ⟨a,ha⟩ := indexCovers hs (by omega : 0 < Q) sm
  have q : 1 < (Q:ℝ) := by exact_mod_cast large
  have facts := cov a (by rw [ha]; exact q)
  rw [ha] at facts
  let A := windowBoxPositions S J (fun _ : Unit => a) δ m
  let H := windowBoxSize S (J := J) (fun _ : Unit => a) Q δ m
  have cap := bounds a (by rw [ha])
  have pick (r : ℕ) : ∃ z : Option (Tag S J), 0 < r → r.primeFactors ⊆ S →
      match z with
      | some j => j ∈ A ∧ r ∣ H j ∧ (H j:ℝ) ≤ (Q:ℝ)^ρ*r
      | none => (∀ j ∈ A, ¬r ∣ H j) ∧ (Q:ℝ)^(1-δ) < r := by
    by_cases hr : 0 < r ∧ r.primeFactors ⊆ S
    · rcases selectOwner A H Q δ _ _ q dp cost (fun j hj => (cap j hj).2)
        r ((facts.2.2 r hr.1 hr.2).1) (by positivity) with ⟨j,hj,d,c⟩|out
      · exact ⟨some j,fun _ _ => ⟨hj,d,c⟩⟩
      · exact ⟨none,fun _ _ => out⟩
    exact ⟨none,fun p s => (hr ⟨p,s⟩).elim⟩
  choose owner spec using pick
  exact ⟨⟨a,ha.symm,A,H,rfl,rfl,facts.1,fun j hj => (facts.2.1 j hj).2,
    fun j hj => (cap j hj).1,owner,spec⟩⟩
end
end I4Descenso
