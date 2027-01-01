import ArticleOne.I4DescensoOuter
namespace I4Descenso
open ArticleI ArticleI.Manuscript Finset Filter Real Mesh PowerSeries
open scoped Classical
noncomputable section
variable {S : Alphabet} {I : Type} {J D budget Q : ℕ} {ρ δ m η : ℝ}
  {N K₀ F f : ℕ} [NeZero N] [NeZero f] {M : Mesh S J Q δ ρ m}
  {cat : Catalogue S budget (boxes S J)}

structure RegularType (L : Columns S I) (r : I) (N K₀ F : ℕ) where
  g : ℕ
  [nz : NeZero g]
  eq : L.f r = g
  dvd : g ∣ N
  cap : g ≤ F
  seed : (chosenSeeds g).I
  k : Fin (K₀+1)
  order : L.order r = k.val
  c : ℕ → ℚ
  value : ∀ s t : ℕ, 0 < t →
    ((L.psi r s t:ℚ):ℂ) = c s * embed (zeroExtension ((chosenSeeds g).v seed) (t:ZMod g))

attribute [instance] RegularType.nz
variable {L : Columns S I} {r : I}

def RegularType.hit (R : RegularType L r N K₀ F) (i : (chosenSeeds f).I)
    (k : Fin (K₀+1)) (Q : ℕ) : ℚ :=
  if R.g = f ∧ HEq R.seed i ∧ R.k = k then R.c Q else 0

omit [NeZero N] in
theorem RegularType.unit (hs : PrimeSet S) (R : RegularType L r N K₀ F) (s t : ℕ) (tp : 0 < t)
    (nz : L.psi r s t ≠ 0) : ∀ p : S, p.val ∣ L.f r → ¬p.val ∣ t := by
  intro p dv pt
  rw [R.eq] at dv
  have bad : ¬ IsUnit (t : ZMod R.g) := by
    intro ht
    have cp := (ZMod.isUnit_iff_coprime t R.g).mp ht
    have div := Nat.dvd_gcd pt dv
    rw [cp.gcd_eq_one] at div
    exact (hs _ p.property).one_lt.not_ge (Nat.le_of_dvd Nat.one_pos div)
  have v := R.value s t tp
  simp [zeroExtension,bad] at v
  exact nz v

theorem sampleFinset {α : Type} (G : Nodes M cat I N K₀ F)
    (i : (chosenSeeds f).I) (k : Fin (K₀+1)) (T : Finset α)
    (x : α → Samples N K₀) (c : α → ℂ)
    (h : ∀ s ∈ T, SampleSum G i k (x s) (c s)) :
    SampleSum G i k (∑ s ∈ T, x s) (∑ s ∈ T, c s) := by
  induction T using Finset.induction_on with
  | empty => simp only [sum_empty]; exact .zero
  | @insert s T hs ih =>
    rw [sum_insert hs,sum_insert hs]
    exact .add (h s (mem_insert_self _ _)) (ih fun t ht => h t (mem_insert_of_mem ht))

theorem directTerm (G : Nodes M cat I N K₀ F) (i : (chosenSeeds f).I)
    (k : Fin (K₀+1)) (R : RegularType L r N K₀ F) (le : R.g ≤ f) (w : ℚ) :
    SampleSum G i k (fun a j => ((w*R.c Q:ℚ):ℂ) *
      component (periodicSeed R.g R.k.val ((chosenSeeds R.g).v R.seed)) (G.u a j))
      ((w*R.hit i k Q:ℚ):ℂ) := by
  rcases le.eq_or_lt with eq|lt
  · subst f
    have e : (inferInstance : NeZero R.g) = R.nz := Subsingleton.elim _ _
    have hit := SampleSum.direct (G := G) (i := i) (k := k) R.seed R.k ((w*R.c Q:ℚ):ℂ)
    simpa [RegularType.hit,e,mul_ite,apply_ite Rat.cast] using hit
  · simp only [RegularType.hit,lt.ne,false_and,ite_false,mul_zero,Rat.cast_zero]
    have pos (a j) : 0 < G.u a j := by
      exact_mod_cast zero_lt_one.trans_le (G.large.trans (G.bounds a j).1)
    simpa using SampleSum.lower (G := G) (i := i) (k := k) R.dvd ((chosenSeeds R.g).v R.seed) R.k 1 0
      ((w*R.c Q:ℚ):ℂ) (by simpa using pos) le (Or.inl lt)
end
end I4Descenso
