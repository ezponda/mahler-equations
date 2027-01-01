import ArticleOne.I4ContactoDelta
open ArticleI MvPolynomial Finset Real
open scoped Classical
namespace I4Contacto
noncomputable section
variable {S : Alphabet} {L : Labels} {ι : Type} [Fintype ι]

theorem axisSolution (hs : PrimeSet S) (x : S) (D : MvPolynomial S K)
    (nd : D ≠ 0) (cone : ∀ b ∈ D.support, logWeight hs x (log x.val) b ≤ 0)
    (f : Series) (z : PowerSeries.constantCoeff f = 0)
    (rhs : applyOp S D f ∈ seedSpace) : SolutionOn {x.val} f := by
  have hp := hs x.val x.property
  have h : ({x.val} : Alphabet) ⊆ S := singleton_subset_iff.mpr x.property
  have small : PrimeSet {x.val} := by simpa [PrimeSet]
  let P : MvPolynomial (↥({x.val} : Alphabet)) K :=
    ∑ b ∈ D.support, monomial (Finsupp.single (singlePrime x.val) (b x)) (D.coeff b)
  have e : widen h P = D := by
    unfold P
    rw [map_sum]
    refine Eq.trans (sum_congr rfl ?_) (as_sum D).symm
    intro b hb
    have low := cone b hb
    change log (index S b) - b x*log x.val ≤ 0 at low
    have pb := indexPos hs b
    have pp := pow_pos hp.pos (b x)
    have xp := hp.pos
    have le : index S b ≤ x.val^(b x) := by
      have t : log (index S b) ≤ log ((x.val:ℝ)^(b x)) := by rw [log_pow]; linarith
      exact_mod_cast (log_le_log_iff (by positivity) (by positivity)).mp t
    have ge : x.val^(b x) ≤ index S b := by
      rw [(offAxis hs x b).1]
      exact Nat.le_mul_of_pos_right _ (indexPos hs _)
    have a : Finsupp.single x (b x) = b := by
      apply indexInj hs
      rw [le_antisymm le ge,index,Finset.prod_eq_single x,Finsupp.single_eq_same]
      · intro j _ ne
        rw [Finsupp.single_eq_of_ne ne,pow_zero]
      · simp
    rw [widen,rename_monomial,Finsupp.mapDomain_single]
    exact congrArg (fun v => monomial v (D.coeff b)) a
  refine ⟨small,z,P,fun t => nd (by rw [← e,t,map_zero]),seedSpaceAllowed ?_⟩
  rwa [← widenAction small hs h P z,e]

theorem axisContact (hs : PrimeSet S) (x : S) (D : MvPolynomial S K)
    (nd : D ≠ 0) (cone : ∀ b ∈ D.support, logWeight hs x (log x.val) b ≤ 0)
    (f : ι → Series) (z : ∀ i, PowerSeries.constantCoeff (f i) = 0)
    (rhs : ∀ i, applyOp S D (f i) ∈ seedSpace)
    (fix : ∀ i, f i ∈ fixedMod x.val) (li : LinearIndependent K (cl ∘ f)) :
    contactList f :=
  oneAxisContact (hs _ x.property) f (fun i => axisSolution hs x D nd cone _ (z i) (rhs i)) fix li
