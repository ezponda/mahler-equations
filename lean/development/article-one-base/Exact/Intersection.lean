import Exact.Average

/-! Intersect all congruences modulo the p-variable. A factor common to
the multiplier and the old denominator becomes a unit by retraction. -/
noncomputable section
namespace ArticleI
open MvPolynomial
variable {S T : Alphabet}

theorem congruenceMultiplier (P A x : MvPolynomial T K)
    (h : ∀ n : ℕ, ∃ C, P ∣ A-x^n*C) :
    ∃ B, (x ∣ 1-B) ∧ P ∣ B*A := by
  let I := Ideal.span ({P} : Set (MvPolynomial T K))
  let J := Ideal.span ({x} : Set (MvPolynomial T K))
  let π := Ideal.Quotient.mk I
  have inAll : π A ∈ (⨅ n : ℕ, J^n • ⊤ : Submodule (MvPolynomial T K)
      (MvPolynomial T K ⧸ I)) := by
    rw [Submodule.mem_iInf]
    intro n
    obtain ⟨C,c⟩ := h n
    have e : π (A-x^n*C) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.mem_span_singleton.mpr c)
    rw [map_sub,sub_eq_zero,map_mul] at e
    rw [e]
    exact Submodule.smul_mem_smul
      (Ideal.pow_mem_pow (show x ∈ J from Ideal.subset_span (by simp)) n)
      (show π C ∈ (⊤ : Submodule (MvPolynomial T K) (MvPolynomial T K ⧸ I)) from Submodule.mem_top)
  obtain ⟨r,hr⟩ := (J.mem_iInf_smul_pow_eq_bot_iff (π A)).mp inAll
  refine ⟨1-r.val,by rw [sub_sub_cancel];exact Ideal.mem_span_singleton.mp r.property,?_⟩
  apply Ideal.mem_span_singleton.mp
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change π ((1-r.val)*A) = 0
  change π r.val * π A = π A at hr
  rw [map_mul,map_sub,map_one,sub_mul,one_mul,hr,sub_self]

theorem outsideIntersection (h : S ⊆ T) (p : T) (absent : p.val ∉ S)
    {P : MvPolynomial S K} (nz : P ≠ 0) {A : MvPolynomial T K}
    (cong : ∀ n : ℕ, ∃ C, widen h P ∣ A-X p^n*C) :
    widen h P ∣ A := by
  obtain ⟨B,hb,d⟩ := congruenceMultiplier _ _ _ cong
  have rel : IsRelPrime (widen h P) B := by
    intro D d1 d2
    obtain ⟨Q,rfl,_⟩ := divisorDescent h nz d1
    have e := map_dvd (restrictOp S T) hb
    have z : restrictOp S T (X p) = 0 := by simp [restrictOp,absent]
    rw [z,zero_dvd_iff,map_sub,map_one,sub_eq_zero] at e
    have u := map_dvd (restrictOp S T) d2
    rw [retractOp,← e] at u
    exact (isUnit_of_dvd_one u).map _
  exact rel.dvd_of_dvd_mul_left d
end ArticleI
