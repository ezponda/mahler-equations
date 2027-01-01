import BandGrading

/-! Eventual exclusion of shared grades through their directional limits. -/
namespace ArticleI.Manuscript
open Filter Finset
open scoped Topology

/-- Distinct unit-weight limiting directions cannot share a ray grade
at arbitrarily large common scales. -/
theorem rayGradesEventuallyDistinct {S : Type} [Fintype S]
    (u : S →₀ ℕ) (a b : ℕ → S →₀ ℕ) (T : ℕ → ℝ) (v z w : S → ℝ)
    (hu : 0 < ∑ q : S, w q * u q)
    (ha : ∀ p, Tendsto (fun n => (a n p : ℝ)/T n) atTop (𝓝 (v p)))
    (hb : ∀ p, Tendsto (fun n => (b n p : ℝ)/T n) atTop (𝓝 (z p)))
    (vone : ∑ q : S, w q*v q = 1) (zone : ∑ q : S, w q*z q = 1)
    (distinct : v ≠ z) :
    ∀ᶠ n in atTop, rayBandGrade u (a n) ≠ rayBandGrade u (b n) := by
  by_contra no
  have freq : ∃ᶠ n in atTop, rayBandGrade u (a n) = rayBandGrade u (b n) := by
    simpa [Filter.Frequently] using no
  obtain ⟨φ,mono,eq⟩ := Nat.exists_strictMono_subsequence (Filter.frequently_atTop'.mp freq)
  apply distinct
  funext p
  have e := rayGradeLimit u (a ∘ φ) (b ∘ φ) (T ∘ φ) v z w
    (fun p => (ha p).comp mono.tendsto_atTop)
    (fun p => (hb p).comp mono.tendsto_atTop) (Eventually.of_forall eq) p
  rw [vone,zone,sub_self,mul_zero] at e
  exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_right hu.ne')

/-- When the comparison sequence has scaled limit zero, sharing a
grade forces the band direction to be the normalized ray itself. -/
theorem rayGradesEventuallyMissBounded {S : Type} [Fintype S]
    (u : S →₀ ℕ) (a b : ℕ → S →₀ ℕ) (T : ℕ → ℝ) (v w : S → ℝ)
    (hu : 0 < ∑ q : S, w q * u q)
    (ha : ∀ p, Tendsto (fun n => (a n p : ℝ)/T n) atTop (𝓝 (v p)))
    (hb : ∀ p, Tendsto (fun n => (b n p : ℝ)/T n) atTop (𝓝 0))
    (vone : ∑ q : S, w q*v q = 1)
    (distinct : v ≠ fun p => (u p : ℝ)/(∑ q : S, w q*u q)) :
    ∀ᶠ n in atTop, rayBandGrade u (a n) ≠ rayBandGrade u (b n) := by
  by_contra no
  have freq : ∃ᶠ n in atTop, rayBandGrade u (a n) = rayBandGrade u (b n) := by
    simpa [Filter.Frequently] using no
  obtain ⟨φ,mono,eq⟩ := Nat.exists_strictMono_subsequence (Filter.frequently_atTop'.mp freq)
  apply distinct
  funext p
  apply (eq_div_iff hu.ne').mpr
  have e := rayGradeLimit u (a ∘ φ) (b ∘ φ) (T ∘ φ) v (fun _ => 0) w
    (fun p => (ha p).comp mono.tendsto_atTop)
    (fun p => (hb p).comp mono.tendsto_atTop) (Eventually.of_forall eq) p
  simpa [vone] using e

/-- Uniform version for entire support groups. An arbitrarily late
collision would give a single pair of exponent sequences after
subsequence extraction. -/
theorem rayGradeSetsEventuallyDistinct {S : Type} [Fintype S]
    (u : S →₀ ℕ) (A B : ℕ → Set (S →₀ ℕ)) (T : ℕ → ℝ) (v z w : S → ℝ)
    (ha : ∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∀ a ∈ A n,
      dist (fun p => (a p : ℝ)/T n) v < ε)
    (hb : ∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∀ b ∈ B n,
      dist (fun p => (b p : ℝ)/T n) z < ε)
    (incompatible : ∃ p, (v p-z p) * (∑ q : S, w q * u q) ≠
      (u p : ℝ) * ((∑ q : S, w q*v q) - ∑ q : S, w q*z q)) :
    ∀ᶠ n in atTop, ∀ a ∈ A n, ∀ b ∈ B n, rayBandGrade u a ≠ rayBandGrade u b := by
  classical
  by_contra no
  have freq : ∃ᶠ n in atTop, ∃ a ∈ A n, ∃ b ∈ B n, rayBandGrade u a = rayBandGrade u b := by
    simpa [Filter.Frequently] using no
  obtain ⟨φ,mono,eq⟩ := Nat.exists_strictMono_subsequence (Filter.frequently_atTop'.mp freq)
  choose a ap b bp grade using eq
  have av : Tendsto (fun n p => (a n p : ℝ)/(T (φ n))) atTop (𝓝 v) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hp
    exact (mono.tendsto_atTop.eventually (ha ε hp)).mono fun n hn => hn (a n) (ap n)
  have bv : Tendsto (fun n p => (b n p : ℝ)/(T (φ n))) atTop (𝓝 z) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hp
    exact (mono.tendsto_atTop.eventually (hb ε hp)).mono fun n hn => hn (b n) (bp n)
  obtain ⟨p,hp⟩ := incompatible
  exact hp (rayGradeLimit u a b (T ∘ φ) v z w (tendsto_pi_nhds.mp av)
    (tendsto_pi_nhds.mp bv) (Eventually.of_forall grade) p)

/-- Freeze one choice of witnesses along a subsequence when the
accuracy parameter improves. No choice at one accuracy changes any
other witness on the extracted sequence. -/
theorem diagonalBandWitnesses {A : Type} (P : ℕ → ℕ → A → Prop)
    (eventual : ∀ m : ℕ, ∀ᶠ n in atTop, ∃ a : A, P m n a) :
    ∃ (φ : ℕ → ℕ) (a : ℕ → A), StrictMono φ ∧ ∀ n, P n (φ n) (a n) := by
  classical
  have large (m : ℕ) := eventually_atTop.mp (eventual m)
  choose N hN using large
  let φ : ℕ → ℕ := Nat.rec (N 0) (fun n k => max (N (n+1)) (k+1))
  have ge (n : ℕ) : N n ≤ φ n := by
    cases n
    · exact le_rfl
    · exact le_max_left _ _
  have mono : StrictMono φ := strictMono_nat_of_lt_succ fun n =>
    (Nat.lt_succ_self (φ n)).trans_le (le_max_right _ _)
  have ex (n : ℕ) := hN n (φ n) (ge n)
  choose a ha using ex
  exact ⟨φ,a,mono,ha⟩

end ArticleI.Manuscript
