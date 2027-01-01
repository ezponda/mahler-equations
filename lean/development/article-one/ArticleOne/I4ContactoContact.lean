import ArticleOne.I4ContactoStep
open ArticleI MvPolynomial Finset
open scoped Classical
namespace I4Contacto
noncomputable section
variable {S : Alphabet} {ι : Type} [Fintype ι] {h d : ℕ}

lemma germLimit {P : Form ι} (deg : Degrees h d P) : limited d (toGerm P) := by
  intro b t
  rw [toGerm,coeff_sum]
  apply sum_eq_zero
  intro a ha
  rw [coeff_monomial,ite_eq_right]
  rintro rfl
  have v := (deg a ha).2
  rw [Finsupp.degree_eq_sum,Fintype.sum_option] at v
  rw [Finsupp.degree_eq_sum] at t
  change d < ∑ i, a (some i) at t
  omega

-- Double induction of Exact.FastDescent, using the zero-slope replacement.
theorem zeroPrecision (hs : PrimeSet S) (x : S) (f : ι → Series)
    (sol : ∀ i, SolutionOn S (f i)) (fix : ∀ i, f i ∈ fixedMod x.val)
    (li : LinearIndependent K (cl ∘ f)) (clear : linearClearing x.val f) (d : ℕ) :
    ∃ B : ℕ, ∀ h n : ℕ, ∀ P : GermPoly ι, P ≠ 0 → limited d P → budget h P →
      eval f P ∈ precision n → n ≤ B*(h+1) := by
  induction d with
  | zero =>
    refine ⟨1,?_⟩
    intro h n P ne bd a high
    by_contra! hi
    have e : P.coeff 0 = 0 := by
      rw [limitedConstant bd,eval_C] at high
      apply PowerSeries.ext
      intro i
      rw [map_zero (PowerSeries.coeff i)]
      by_cases t : i < n
      · exact PowerSeries.X_pow_dvd_iff.mp (Ideal.mem_span_singleton.mp high) i t
      exact shortVanish (a 0) (by omega)
    exact ne ((limitedConstant bd).trans (by rw [e,map_zero]))
  | succ d ih =>
    obtain ⟨B,red⟩ := zeroReplacement hs x f sol fix li clear d
    obtain ⟨A,t⟩ := ih
    have aux (l : ℕ) : ∃ C : ℕ, ∀ h n : ℕ, ∀ P : GermPoly ι, P ≠ 0 → limited (d+1) P →
        budget h P → (topSet (d+1) P).card ≤ l →
        eval f P ∈ precision n → n ≤ C*(h+1) := by
      induction l with
      | zero =>
        refine ⟨A,?_⟩
        intro h n P ne bd a cnt
        exact t h n P ne (limitedOfEmpty bd (card_eq_zero.mp (Nat.eq_zero_of_le_zero cnt))) a
      | succ l lower =>
        obtain ⟨C,c⟩ := lower
        refine ⟨A+C*B,?_⟩
        intro h n P ne bd a cnt high
        rw [add_mul,mul_assoc]
        by_cases z : topSet (d+1) P = ∅
        · exact (t h n P ne (limitedOfEmpty bd z) a high).trans (Nat.le_add_right _ _)
        obtain ⟨H,Q,b,nq,q,pr,r,ev⟩ := red h n P bd a (nonempty_iff_ne_empty.mpr z) high
        exact (c H n Q nq q pr (by omega) ev).trans
          ((Nat.mul_le_mul_left C b).trans (Nat.le_add_left _ _))
    obtain ⟨C,c⟩ := aux (Fintype.card (ι → Fin (d+1+1)))
    exact ⟨C,fun h n P ne bd pr => c h n P ne bd pr (topCard P _)⟩

theorem zeroContact (hs : PrimeSet S) (x : S) (f : ι → Series)
    (sol : ∀ i, SolutionOn S (f i)) (fix : ∀ i, f i ∈ fixedMod x.val)
    (li : LinearIndependent K (cl ∘ f)) (clear : linearClearing x.val f) : contactList f := by
  intro d
  obtain ⟨B,b⟩ := zeroPrecision hs x f sol fix li clear d
  refine ⟨B,?_⟩
  intro h P ne deg
  by_contra! e
  apply Nat.not_succ_le_self (B*(h+1))
  apply b h _ _ (germNonzero ne) (germLimit deg) (germBudget deg)
  rw [germValue]
  exact Ideal.mem_span_singleton.mpr (PowerSeries.X_pow_dvd_iff.mpr (fun i hi => e i (by omega)))
