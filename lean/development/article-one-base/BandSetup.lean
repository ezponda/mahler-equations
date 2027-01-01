import BandRankFailure
import BandDenominators

/-! Synchronize the rank counterexample with the reduced operator fractions. -/
namespace ArticleI.Manuscript
open Finset MvPowerSeries Filter
open scoped Classical Topology

/-- A failure of the band assertion for fixed rows would give one fixed
reduced denominator and a single sequence of scales, centres and
combinations. Degree and width bounds precede the choice of combinations. -/
theorem fixedBandCountersequence {I : Type} [Fintype I] (S : Alphabet) (hs : PrimeSet S)
    (B : I → RowRing S) (regular : ∀ i, RegularOperator S (B i)) (J : ℕ)
    (failure : ∀ C > (1:ℝ), ∀ η > (0:ℝ), ∀ L₀ > (1:ℝ),
      ∃ L ≥ L₀, ∃ centres : Fin J → (S → ℝ),
        Submodule.span K ((fun a i => coeff a (B i)) ''
          {a | L ≤ (index S a : ℝ) ∧ (index S a : ℝ) ≤ C*L ∧
            ∀ j, η ≤ ‖(fun p : S => (a p : ℝ)/Real.log L) - centres j‖}) ≠ ⊤) :
    ∃ (C W : ℝ) (H : ℕ) (Q : MvPolynomial S K)
      (A : ℕ → MvPolynomial S K) (L : ℕ → ℝ)
      (centres : ℕ → Fin J → (S → ℝ)) (c : ℕ → I → K) (r : ℕ → ℝ),
      1 < C ∧ 0 < W ∧ MvPolynomial.constantCoeff Q = 1 ∧
      (∀ p : S, Real.log (p.val : ℝ) ≤ W) ∧ W*Q.totalDegree ≤ Real.log C ∧
      Tendsto (fun n => Real.log (L n)) atTop atTop ∧ (∀ n, 1 < L n) ∧
      Tendsto r atTop (𝓝 0) ∧
      (∀ n, c n ≠ 0 ∧ (A n).totalDegree ≤ H ∧ IsRelPrime (A n) Q ∧
        (Q : RowRing S) * (∑ i, c n i • B i) = (A n : RowRing S)) ∧
      ∀ n a, L n ≤ (index S a : ℝ) → (index S a : ℝ) ≤ C*L n →
        coeff a (∑ i, c n i • B i) ≠ 0 →
          ∃ j, ‖(fun p : S => (a p : ℝ)/Real.log (L n)) - centres n j‖ < r n := by
  obtain ⟨D,N,norm,clear⟩ := commonBandDenominator S B regular
  let W : ℝ := 1 + ∑ p : S, Real.log (p.val : ℝ)
  have nonneg (p : S) : 0 ≤ Real.log (p.val : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (hs p p.property).pos)
  have hp : 0 < W := by
    have := sum_nonneg (fun p _ => nonneg p) (s := (univ : Finset S))
    change 0 < 1 + ∑ p : S, Real.log (p.val : ℝ)
    exact add_pos_of_pos_of_nonneg zero_lt_one this
  have weights (p : S) : Real.log (p.val : ℝ) ≤ W := by
    change Real.log (p.val : ℝ) ≤ 1 + ∑ q : S, Real.log (q.val : ℝ)
    exact (single_le_sum (fun q _ => nonneg q) (mem_univ p)).trans
      (le_add_of_nonneg_left zero_le_one)
  let C := Real.exp (W*D.totalDegree+1)
  have gt : 1 < C := Real.one_lt_exp_iff.mpr (by positivity)
  obtain ⟨L,centres,c,large,positive,nonzero,band⟩ := bandFailureSequence S B J C (failure C gt)
  let H := univ.sup fun i => (N i).totalDegree
  have bound (i : I) : (N i).totalDegree ≤ H := le_sup (f := fun i => (N i).totalDegree) (mem_univ i)
  obtain ⟨φ,Q,A,mono,dvd,q1,rows⟩ :=
    fixedReducedBandRows D norm N H bound c (fun n => ∑ i, c n i • B i) (fun n => clear (c n))
  have dn : D ≠ 0 := by
    intro z
    simpa [z] using norm
  have qbound : (Q.totalDegree : ℝ) ≤ D.totalDegree := by
    exact_mod_cast MvPolynomial.totalDegree_le_of_dvd_of_isDomain dvd dn
  have paid : W*Q.totalDegree ≤ Real.log C := by
    rw [show Real.log C = W*D.totalDegree+1 from Real.log_exp _]
    linarith [mul_le_mul_of_nonneg_left qbound hp.le]
  have radius : Tendsto (fun n : ℕ => 1/((n:ℝ)+1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_mono
      (fun _ => le_add_of_nonneg_right (show (0:ℝ) ≤ 1 by norm_num))
      (tendsto_natCast_atTop_atTop (R := ℝ)))
  refine ⟨C,W,H,Q,A,L ∘ φ,centres ∘ φ,c ∘ φ,fun n => 1/((φ n:ℝ)+1),
    gt,hp,q1,weights,paid,large.comp mono.tendsto_atTop,fun n => positive (φ n),radius.comp mono.tendsto_atTop,?_,?_⟩
  · intro n
    exact ⟨nonzero (φ n),(rows n).1,(rows n).2.1,(rows n).2.2⟩
  · intro n a lo hi hn
    exact band (φ n) a lo hi hn

/-- The actual remainders along a reduced countersequence break into
a bounded number of groups with distinct unit-weight limits. -/
theorem compactOperatorGroups (S : Alphabet) [Nonempty (↥S)] (hs : PrimeSet S)
    (J H : ℕ) (D : MvPolynomial S K) (A : ℕ → MvPolynomial S K)
    (B : ℕ → RowRing S) (L r : ℕ → ℝ) (centres : ℕ → Fin J → (S → ℝ))
    (C W : ℝ) (hC : 1 < C) (hW : 0 ≤ W)
    (weights : ∀ p : S, Real.log (p.val : ℝ) ≤ W)
    (paid : W*D.totalDegree ≤ Real.log C)
    (large : Tendsto (fun n => Real.log (L n)) atTop atTop)
    (positive : ∀ n, 0 < L n) (small : Tendsto r atTop (𝓝 0))
    (rows : ∀ n, (A n).totalDegree ≤ H ∧ (A n : RowRing S) = (D : RowRing S)*B n)
    (cover : ∀ n a, L n ≤ (index S a : ℝ) → (index S a : ℝ) ≤ C*L n →
      coeff a (B n) ≠ 0 →
        ∃ j, ‖(fun p : S => (a p : ℝ)/Real.log (L n)) - centres n j‖ < r n) :
    ∃ (φ : ℕ → ℕ) (directions : Finset (S → ℝ)), StrictMono φ ∧ directions.card ≤ J ∧
      (∀ y ∈ directions, (∀ p, 0 ≤ y p) ∧ ∑ p : S, Real.log (p.val : ℝ)*y p = 1) ∧
      ∀ ε > (0:ℝ), ∀ᶠ n in atTop,
        ∃ (U : MvPolynomial S K) (E : directions → MvPolynomial S K),
          A (φ n) = D*U + ∑ j, E j ∧
          (∀ j a, a ∈ (E j).support →
            dist (fun p : S => (a p : ℝ)/Real.log (L (φ n))) j.val < ε) ∧
          (∀ j k, j ≠ k → Disjoint (E j).support (E k).support) := by
  let w (p : S) := Real.log (p.val : ℝ)
  let T (n : ℕ) := max 1 (Real.log (L n))
  let retained (n : ℕ) (b : S →₀ ℕ) : Prop :=
    L n ≤ (index S b : ℝ) ∧ (index S b : ℝ) ≤ C*L n ∧ coeff b (B n) ≠ 0
  let points (n : ℕ) : Set (S → ℝ) := {a | ∃ b : S →₀ ℕ,
    T n = Real.log (L n) ∧ retained n b ∧ a = fun p => (b p : ℝ)}
  have wlow (p : S) : Real.log 2 ≤ w p :=
    Real.log_le_log (by norm_num) (by exact_mod_cast (hs p p.property).two_le)
  have hc : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have tpos (n : ℕ) : 0 < T n := zero_lt_one.trans_le (le_max_left _ _)
  have tlarge : Tendsto T atTop atTop := by
    exact tendsto_atTop_mono (fun n => le_max_right _ _) large
  have tband (n : ℕ) : ∀ a ∈ points n, (∀ p, 0 ≤ a p) ∧
      T n ≤ (∑ p, w p*a p) ∧ (∑ p, w p*a p) ≤ T n + Real.log C := by
    rintro a ⟨b,ht,hr,rfl⟩
    refine ⟨fun p => Nat.cast_nonneg _,?_⟩
    rw [show (∑ p : S, w p * (b p : ℝ)) = Real.log (index S b) from
      (logarithmicBandIndex hs b).symm,ht,← Real.log_mul (positive n).ne'
        (zero_lt_one.trans hC).ne',mul_comm (L n) C]
    exact ⟨Real.log_le_log (positive n) hr.1,
      Real.log_le_log (by exact_mod_cast indexPos hs b) hr.2.1⟩
  have tcover (n : ℕ) : ∀ a ∈ points n, ∃ j,
      dist (fun p => a p/T n) (centres n j) ≤ r n := by
    rintro a ⟨b,ht,hr,rfl⟩
    obtain ⟨j,hj⟩ := cover n b hr.1 hr.2.1 hr.2.2
    exact ⟨j,by rw [ht,dist_eq_norm]; exact hj.le⟩
  obtain ⟨φ,Y,mono,card,unit,regions⟩ :=
    weightedBandSubsequence w (Real.log 2) (Real.log C) hc wlow T tpos tlarge
      points tband centres r small tcover
  refine ⟨φ,Y,mono,by simpa using card,unit,?_⟩
  intro ε hp
  have half : 0 < ε/2 := by linarith
  have eventuallyLarge := (large.comp mono.tendsto_atTop).eventually_ge_atTop (max 1 (W*H))
  have shift : Tendsto (fun n => (D.totalDegree : ℝ)/Real.log (L (φ n))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (large.comp mono.tendsto_atTop)
  filter_upwards [eventuallyLarge,shift.eventually_lt_const half,regions (ε/2) half] with n big cost near
  change max 1 (W*(H:ℝ)) ≤ Real.log (L (φ n)) at big
  have scale : 1 ≤ Real.log (L (φ n)) := (le_max_left _ _).trans big
  have ht : T (φ n) = Real.log (L (φ n)) := max_eq_right scale
  have pa : W*(A (φ n)).totalDegree ≤ Real.log (L (φ n))+Real.log C := by
    have d : ((A (φ n)).totalDegree : ℝ) ≤ H := by exact_mod_cast (rows (φ n)).1
    have pay := mul_le_mul_of_nonneg_left d hW
    have b := (le_max_right (1:ℝ) (W*H)).trans big
    linarith [Real.log_pos hC]
  let region (j : Y) (b : S →₀ ℕ) : Prop :=
    dist (fun p : S => (b p : ℝ)/Real.log (L (φ n))) j.val < ε/2
  have cv (b : S →₀ ℕ) (l : L (φ n) ≤ (index S b : ℝ))
      (h : (index S b : ℝ) ≤ C*L (φ n)) (nz : coeff b (B (φ n)) ≠ 0) :
      ∃ j : Y, region j b := by
    obtain ⟨y,hy,close⟩ := near (fun p : S => (b p : ℝ)) ⟨b,ht,⟨l,h,nz⟩,rfl⟩
    rw [ht] at close
    exact ⟨⟨y,hy⟩,close⟩
  obtain ⟨U,E,eq,shape,disj⟩ := logarithmicOperatorBoundary hs D (A (φ n)) (B (φ n))
    (rows (φ n)).2 (L (φ n)) C W (positive (φ n)) (zero_lt_one.trans hC)
    hW weights paid pa region cv
  refine ⟨U,E,eq,?_,disj⟩
  intro j a ha
  obtain ⟨d,b,rfl,hd,_,_,_,close⟩ := shape j a ha
  have step : dist (fun p : S => ((d+b) p : ℝ)/Real.log (L (φ n)))
      (fun p : S => (b p : ℝ)/Real.log (L (φ n))) ≤ (D.totalDegree : ℝ)/Real.log (L (φ n)) := by
    have pT : 0 < Real.log (L (φ n)) := zero_lt_one.trans_le scale
    apply (dist_pi_le_iff (div_nonneg (Nat.cast_nonneg _) pT.le)).mpr
    intro p
    have dp : (d p : ℝ) ≤ D.totalDegree := by
      exact_mod_cast (MvPolynomial.le_degreeOf_of_mem_support p hd).trans (MvPolynomial.degreeOf_le_totalDegree D p)
    simp only [Real.dist_eq,Finsupp.add_apply,Nat.cast_add,add_div,add_sub_cancel_right]
    rw [abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) pT.le)]
    exact div_le_div_of_nonneg_right dp pT.le
  change dist (fun p : S => (b p : ℝ)/Real.log (L (φ n))) j.val < ε/2 at close
  exact (dist_triangle _ (fun p : S => (b p : ℝ)/Real.log (L (φ n))) _).trans_lt
    ((add_lt_add (step.trans_lt cost) close).trans_le (by linarith))

/-- The nonzero combinations supplied by failure of spanning are
the same combinations whose reduced remainders we decompose. -/
theorem groupedBandCountersequence {I : Type} [Fintype I] (S : Alphabet) [Nonempty (↥S)]
    (hs : PrimeSet S) (B : I → RowRing S) (regular : ∀ i, RegularOperator S (B i)) (J : ℕ)
    (failure : ∀ C > (1:ℝ), ∀ η > (0:ℝ), ∀ L₀ > (1:ℝ),
      ∃ L ≥ L₀, ∃ centres : Fin J → (S → ℝ),
        Submodule.span K ((fun a i => coeff a (B i)) ''
          {a | L ≤ (index S a : ℝ) ∧ (index S a : ℝ) ≤ C*L ∧
            ∀ j, η ≤ ‖(fun p : S => (a p : ℝ)/Real.log L) - centres j‖}) ≠ ⊤) :
    ∃ (H : ℕ) (D : MvPolynomial S K) (A : ℕ → MvPolynomial S K)
      (T : ℕ → ℝ) (c : ℕ → I → K) (directions : Finset (S → ℝ)),
      MvPolynomial.constantCoeff D = 1 ∧ Tendsto T atTop atTop ∧
      directions.card ≤ J ∧
      (∀ y ∈ directions, (∀ p, 0 ≤ y p) ∧ ∑ p : S, Real.log (p.val : ℝ)*y p = 1) ∧
      (∀ n, c n ≠ 0 ∧ (A n).totalDegree ≤ H ∧ IsRelPrime (A n) D ∧
        (D : RowRing S) * (∑ i, c n i • B i) = (A n : RowRing S)) ∧
      ∀ ε > (0:ℝ), ∀ᶠ n in atTop,
        ∃ (U : MvPolynomial S K) (E : directions → MvPolynomial S K),
          A n = D*U + ∑ j, E j ∧
          (∀ (j : directions) a, a ∈ (E j).support →
            dist (fun p : S => (a p : ℝ)/T n) j.val < ε) ∧
          (∀ j k, j ≠ k → Disjoint (E j).support (E k).support) := by
  obtain ⟨C,W,H,D,A,L,centres,c,r,gt,hW,norm,weights,paid,large,lpos,small,rows,cover⟩ :=
    fixedBandCountersequence S hs B regular J failure
  obtain ⟨φ,Y,mono,card,directions,groups⟩ :=
    compactOperatorGroups S hs J H D A (fun n => ∑ i, c n i • B i) L r centres
      C W gt hW.le weights paid large (fun n => zero_lt_one.trans (lpos n)) small
      (fun n => ⟨(rows n).2.1,(rows n).2.2.2.symm⟩) cover
  exact ⟨H,D,A ∘ φ,(fun n => Real.log (L (φ n))),c ∘ φ,Y,norm,large.comp mono.tendsto_atTop,
    card,directions,fun n => rows (φ n),groups⟩

end ArticleI.Manuscript
