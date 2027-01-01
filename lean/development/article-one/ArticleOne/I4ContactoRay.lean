import ArticleOne.I4ContactoScales
open ArticleI MvPolynomial Real
open scoped Classical
namespace I4Contacto
noncomputable section
variable {S : Alphabet} {L : Labels} {ι : Type} [Fintype ι]

theorem rayTest (hs : PrimeSet S) (x : S) (u : Expn S) (r : ℝ)
    (slope : log x.val < r) (wu : logWeight hs x r u = 0) (px : 0 < u x)
    (U : MvPolynomial S K) (N : ι → L → MvPolynomial S K) (f : ι → Series)
    (cone : ∀ b ∈ (1-X x*U).support, logWeight hs x r b ≤ 0)
    (J : ℕ) :
    ∃ B M : ℕ, ∀ k ≥ B,
      let T := fun i => packet x U (k*u x) (N i)
      ∀ g : Rot x.val, IsPrimitiveRoot (rootVal x.val g) (x.val^(k*u x)) →
      (∀ i, increment (f i) g = increment (expression S L (T i)) g) →
      (∀ w : ι → K, (∃ i, w i ≠ 0) →
        ∃ (a : L) (b : S →₀ ℕ), index S (u.erase x)^(k-J) ∣ index S b ∧ b x < k*u x ∧
          (∑ i, w i • T i a).coeff b ≠ 0) →
      ∀ D, 2*D < index S u ^ (k-B) → D < index S u ^ (k-M) →
        rowTestZ D (fun i => increment (f i) g) := by
  obtain ⟨A,C,pa,_,all⟩ := supportCone x U _ N rfl (by rw [sub_sub_cancel]; exact dvd_mul_right _ _)
    (logWeight hs x r) cone (logInject hs x r) u wu
  obtain ⟨H,hh,cap⟩ := finiteUpper L (fun l => log (level l))
  obtain ⟨B,M,jb,sc⟩ := commonScales hs x u r A C H slope wu pa px J
  refine ⟨B,M,?_⟩
  intro k hk T g prim inc detect D big gap
  let q := index S (u.erase x)^(k-J)
  have cp := ((offAxis hs x u).2.pow_right (k-J)).symm
  have qn : q ≠ 0 := pow_ne_zero _ (indexPos hs _).ne'
  have loc (z : Col T) : Located hs x u r A C (k*u x) z.2.2.val := by
    have mem := z.2.2.property
    have a := all (k*u x) z.1 z.2.1 z.2.2.val mem
    refine ⟨?_,a.1,a.2⟩
    have e := mem_support_iff.mp mem
    unfold T packet at e
    rw [cutCoeff] at e
    exact by_contradiction fun v => e (ite_eq_right v)
  have cand (z : Col T) (dv : q ∣ dil T z * level (lab T z)) :
      index S u^(k-B) ∣ dil T z := by
    have pos : 0 < level (lab T z) := by
      cases lab T z with
      | none => exact Nat.one_pos
      | some a => exact a.positive
    exact (sc k hk).1 _ _ pos (cap _ z.2.1.property) (loc z) dv
  refine positiveRowTest hs x f T g prim inc (s := index S u^(k-B))
    (pow_pos (indexPos hs u) _) q.primeFactors q.factorization
    (fun j hj => (Nat.mem_primeFactors.mp hj).1) ?_ cp ?_
    (fun j hj => fiberLoss hs x u jb hk hj) (by omega) ?_ detect ?_
  · intro h
    exact ((hs _ x.property).coprime_iff_not_dvd.mp cp.symm) (Nat.mem_primeFactors.mp h).2.1
  · intro j hj
    exact ((Nat.mem_primeFactors.mp hj).1.pow_dvd_iff_le_factorization qn).mpr le_rfl
  · intro z h
    exact cand z (allFactors qn h)
  · intro z hz dv
    have t := cand z (by rw [hz]; exact dvd_mul_of_dvd_left dv _)
    have le := Nat.le_of_dvd (show 0 < dil T z from indexPos hs _) t
    refine ⟨big.trans_le le,_,gap,(sc k hk).2 _ (loc z) (le.trans (show dil T z ≤ 2*dil T z by omega)),?_⟩
    intro y _ h
    exact (sc k hk).2 _ (loc y) (le.trans h)
