import BandGroups
import Mathlib.Topology.Sequences

/-! Compact extraction for a fixed number of shrinking band regions. -/
namespace ArticleI.Manuscript
open Filter Finset
open scoped Topology

/-- Replace used centres by actual points, then extract a single
subsequence for the whole tuple. The final set of centres automatically
merges equal limits. Unused centres can be replaced by a fixed point of
the compact domain, even if the original centres are unbounded. -/
theorem compactBandRegions {J X : Type} [Fintype J] [MetricSpace X]
    (K₀ : Set X) (compact : IsCompact K₀) (nonempty : K₀.Nonempty)
    (points : ℕ → Set X) (contained : ∀ n, points n ⊆ K₀)
    (centre : ℕ → J → X) (r : ℕ → ℝ)
    (shrinks : Tendsto r atTop (𝓝 0))
    (cover : ∀ n, ∀ x ∈ points n, ∃ j, dist x (centre n j) ≤ r n) :
    ∃ (φ : ℕ → ℕ) (limits : Finset X), StrictMono φ ∧ limits.card ≤ Fintype.card J ∧
      (∀ y ∈ limits, y ∈ K₀) ∧
      ∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∀ x ∈ points (φ n),
        ∃ y ∈ limits, dist x y < ε := by
  classical
  obtain ⟨default,hd⟩ := nonempty
  let h (n : ℕ) (j : J) := ∃ x ∈ points n, dist x (centre n j) ≤ r n
  let sample (n : ℕ) (j : J) : X :=
    if e : h n j then Classical.choose e else default
  have membership (n : ℕ) (j : J) : sample n j ∈ K₀ := by
    by_cases e : h n j
    · simp only [sample,dif_pos e]
      exact contained n (Classical.choose_spec e).1
    · simp [sample,e,hd]
  let domain : Set (J → X) := Set.pi Set.univ (fun _ => K₀)
  have hc : IsCompact domain := isCompact_univ_pi (fun _ => compact)
  have memDomain (n : ℕ) : sample n ∈ domain := fun j _ => membership n j
  obtain ⟨v,hv,φ,mono,converges⟩ := hc.tendsto_subseq memDomain
  let limits := univ.image v
  refine ⟨φ,limits,mono,card_image_le,?_,?_⟩
  · intro y hy
    obtain ⟨j,_,rfl⟩ := mem_image.mp hy
    exact hv j (Set.mem_univ _)
  · intro ε positive
    have rr : ∀ᶠ n in atTop, r (φ n) < ε/4 := by
      exact (shrinks.comp mono.tendsto_atTop).eventually_lt_const (by linarith)
    have nearby : ∀ᶠ n in atTop, ∀ j, dist (sample (φ n) j) (v j) < ε/2 := by
      apply Filter.eventually_all.mpr
      intro j
      exact Metric.tendsto_nhds.mp (tendsto_pi_nhds.mp converges j) _ (by linarith)
    filter_upwards [rr,nearby] with n hn close
    intro x hx
    obtain ⟨j,hj⟩ := cover (φ n) x hx
    have use : h (φ n) j := ⟨x,hx,hj⟩
    have chosen : dist (sample (φ n) j) (centre (φ n) j) ≤ r (φ n) := by
      simp only [sample,dif_pos use]
      exact (Classical.choose_spec use).2
    have near : dist x (sample (φ n) j) ≤ 2*r (φ n) := by
      calc
        _ ≤ dist x (centre (φ n) j) + dist (centre (φ n) j) (sample (φ n) j) := dist_triangle _ _ _
        _ ≤ _ := by rw [dist_comm (centre (φ n) j)]; linarith
    refine ⟨v j,mem_image.mpr ⟨j,mem_univ _,rfl⟩,?_⟩
    exact (dist_triangle x (sample (φ n) j) (v j)).trans_lt (by linarith [close j])

/-- The nonnegative weighted level one is compact when every
coordinate has a strictly positive weight. -/
theorem compactWeightedBandLevel {S : Type} [Fintype S]
    (w : S → ℝ) (positive : ∀ p, 0 < w p) :
    IsCompact {x : S → ℝ | (∀ p, 0 ≤ x p) ∧ (∑ p, w p*x p) = 1} := by
  let box : Set (S → ℝ) := Set.pi Set.univ (fun p => Set.Icc 0 (1/w p))
  let level : Set (S → ℝ) := {x | (∑ p, w p*x p) = 1}
  have closed : IsClosed level := by
    have cont : Continuous (fun x : S → ℝ => ∑ p, w p*x p) := by fun_prop
    exact isClosed_eq cont continuous_const
  have eq : {x : S → ℝ | (∀ p, 0 ≤ x p) ∧ (∑ p, w p*x p) = 1} = box ∩ level := by
    ext x
    constructor
    · rintro ⟨nonneg,mass⟩
      refine ⟨fun p _ => ⟨nonneg p,?_⟩,mass⟩
      apply (le_div_iff₀ (positive p)).mpr
      rw [mul_comm,← mass]
      exact single_le_sum (fun q _ => mul_nonneg (positive q).le (nonneg q)) (mem_univ p)
    · exact fun h => ⟨fun p => (h.1 p (Set.mem_univ _)).1,h.2⟩
  rw [eq]
  exact (isCompact_univ_pi (fun _ => isCompact_Icc)).inter_right closed

/-- Normalizing by the exact weight places a band point on level one.
The point normalized by the lower edge differs by a uniform error. -/
theorem normalizeWeightedBand {S : Type} [Fintype S]
    (w a : S → ℝ) (c T C : ℝ) (hc : 0 < c) (hT : 0 < T)
    (low : ∀ p, c ≤ w p) (nonneg : ∀ p, 0 ≤ a p)
    (hmass : T ≤ ∑ p, w p*a p) (upper : (∑ p, w p*a p) ≤ T+C) :
    let m := ∑ p, w p*a p
    (∀ p, 0 ≤ a p/m) ∧ (∑ p, w p*(a p/m)) = 1 ∧
      dist (fun p => a p/T) (fun p => a p/m) ≤ C/(T*c) := by
  let m := ∑ p, w p*a p
  have hm : 0 < m := hT.trans_le hmass
  have hC : 0 ≤ C := by linarith
  refine ⟨fun p => div_nonneg (nonneg p) hm.le,?_,?_⟩
  · simp_rw [← mul_div_assoc]
    rw [← sum_div]
    exact div_self hm.ne'
  · apply (dist_pi_le_iff (div_nonneg hC (mul_pos hT hc).le)).mpr
    intro p
    rw [Real.dist_eq]
    have eq : a p/T - a p/m = (a p/m)*((m-T)/T) := by
      field_simp
    rw [eq,abs_of_nonneg (mul_nonneg (div_nonneg (nonneg p) hm.le)
      (div_nonneg (sub_nonneg.mpr hmass) hT.le))]
    have term : w p * a p ≤ m :=
      single_le_sum (fun q _ => mul_nonneg (hc.le.trans (low q)) (nonneg q)) (mem_univ p)
    have bound : a p/m ≤ 1/c := by
      apply (le_div_iff₀ hc).mpr
      rw [div_mul_eq_mul_div,div_le_iff₀ hm,one_mul]
      exact (mul_le_mul_of_nonneg_left (low p) (nonneg p)).trans (by simpa [mul_comm] using term)
    calc
      _ ≤ (1/c)*(C/T) := mul_le_mul bound
        (div_le_div_of_nonneg_right (by linarith) hT.le)
        (div_nonneg (sub_nonneg.mpr hmass) hT.le) (by positivity)
      _ = C/(T*c) := by ring

/-- The window's bounded additive width gives limiting directions
of weight exactly one, with a single subsequence for all groups. -/
theorem weightedBandSubsequence {S J : Type} [Fintype S] [Nonempty S] [Fintype J]
    (w : S → ℝ) (c C : ℝ) (hc : 0 < c) (low : ∀ p, c ≤ w p)
    (T : ℕ → ℝ) (posT : ∀ n, 0 < T n) (large : Tendsto T atTop atTop)
    (points : ℕ → Set (S → ℝ))
    (band : ∀ n, ∀ a ∈ points n, (∀ p, 0 ≤ a p) ∧
      T n ≤ (∑ p, w p*a p) ∧ (∑ p, w p*a p) ≤ T n+C)
    (centre : ℕ → J → (S → ℝ)) (r : ℕ → ℝ) (shrinks : Tendsto r atTop (𝓝 0))
    (cover : ∀ n, ∀ a ∈ points n, ∃ j, dist (fun p => a p/T n) (centre n j) ≤ r n) :
    ∃ (φ : ℕ → ℕ) (limits : Finset (S → ℝ)), StrictMono φ ∧
      limits.card ≤ Fintype.card J ∧ (∀ y ∈ limits, (∀ p, 0 ≤ y p) ∧ ∑ p, w p*y p = 1) ∧
      ∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∀ a ∈ points (φ n),
        ∃ y ∈ limits, dist (fun p => a p/T (φ n)) y < ε := by
  classical
  let level : Set (S → ℝ) := {x | (∀ p, 0 ≤ x p) ∧ (∑ p, w p*x p) = 1}
  have positive (p : S) : 0 < w p := hc.trans_le (low p)
  have nonempty : level.Nonempty := by
    obtain ⟨p⟩ := ‹Nonempty S›
    refine ⟨fun q => if q = p then 1/w p else 0, ?_⟩
    constructor
    · intro q
      change 0 ≤ (if q = p then 1/w p else 0)
      split
      · exact div_nonneg zero_le_one (positive p).le
      · exact le_rfl
    · simp [mul_ite,(positive p).ne']
  let adjust (a : S → ℝ) (p : S) := a p / (∑ q, w q*a q)
  let err (n : ℕ) := C/(T n*c)
  have small : Tendsto err atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (large.atTop_mul_const hc)
  let adjusted (n : ℕ) := adjust '' points n
  have ctl (n : ℕ) (a : S → ℝ) (ha : a ∈ points n) :
      adjust a ∈ level ∧ dist (fun p => a p/T n) (adjust a) ≤ err n := by
    obtain ⟨nn,ll,ul⟩ := band n a ha
    obtain ⟨h₁,h₂,d⟩ := normalizeWeightedBand w a c (T n) C hc (posT n) low nn ll ul
    exact ⟨⟨h₁,h₂⟩,d⟩
  have contained (n : ℕ) : adjusted n ⊆ level := by
    rintro _ ⟨a,ha,rfl⟩
    exact (ctl n a ha).1
  have adjustedCover (n : ℕ) : ∀ a ∈ adjusted n, ∃ j, dist a (centre n j) ≤ r n + err n := by
    rintro _ ⟨a,ha,rfl⟩
    obtain ⟨j,hj⟩ := cover n a ha
    refine ⟨j,(dist_triangle _ (fun p => a p/T n) _).trans ?_⟩
    rw [dist_comm (adjust a),add_comm]
    exact add_le_add hj (ctl n a ha).2
  have radius : Tendsto (fun n => r n + err n) atTop (𝓝 0) := by
    simpa using shrinks.add small
  obtain ⟨φ,Y,mono,card,valid,window⟩ :=
    compactBandRegions level (compactWeightedBandLevel w positive) nonempty adjusted
      contained centre (fun n => r n + err n) radius adjustedCover
  refine ⟨φ,Y,mono,card,valid,?_⟩
  intro ε hp
  have half : 0 < ε/2 := by linarith
  filter_upwards [(small.comp mono.tendsto_atTop).eventually_lt_const half,
     window (ε/2) half] with n smallErr close
  intro a ha
  obtain ⟨y,hy,d⟩ := close (adjust a) ⟨a,ha,rfl⟩
  refine ⟨y,hy,(dist_triangle _ (adjust a) _).trans_lt ?_⟩
  have e := (ctl (φ n) a ha).2
  change err (φ n) < ε/2 at smallErr
  linarith

/-- The weighted slab used in the compactness argument is the logarithm
of the manuscript's multiplicative band. -/
theorem logarithmicBandIndex {S : Alphabet} (hs : PrimeSet S) (a : S →₀ ℕ) :
    Real.log (index S a) = ∑ p : S, Real.log (p.val : ℝ) * (a p : ℝ) := by
  classical
  unfold index
  push_cast
  rw [Real.log_prod]
  · simp_rw [Real.log_pow,mul_comm]
  · intro p _
    exact pow_ne_zero _ (by exact_mod_cast (hs p p.property).ne_zero)

/-- A bound on the total degree gives a uniform logarithmic width. -/
theorem bandWidthFromDegree {S : Alphabet} (hs : PrimeSet S)
    (P : MvPolynomial S K) (W : ℝ) (hw : 0 ≤ W)
    (maxWeight : ∀ p : S, Real.log (p.val : ℝ) ≤ W) (a : S →₀ ℕ)
    (ha : a ∈ P.support) :
    Real.log (index S a) ≤ W * P.totalDegree := by
  classical
  rw [logarithmicBandIndex hs]
  calc
    _ ≤ ∑ p : S, W * (a p : ℝ) := sum_le_sum fun p _ =>
      mul_le_mul_of_nonneg_right (maxWeight p) (Nat.cast_nonneg _)
    _ = W * ((a.sum (fun _ n => n) : ℕ) : ℝ) := by
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl),Nat.cast_sum,mul_sum]
    _ ≤ W * P.totalDegree := mul_le_mul_of_nonneg_left (by
      exact_mod_cast (show a.sum (fun _ n => n) ≤ P.totalDegree from
        le_sup (f := fun b => b.sum (fun _ n => n)) ha)) hw

/-- The locally available prefix construction truncates the actual
operator series at a real multiplicative cutoff. -/
theorem logarithmicBandPrefix {S : Alphabet} (hs : PrimeSet S) (L : ℝ) (positive : 0 < L)
    (B : RowRing S) :
    ∃ U : MvPolynomial S K, ∀ a,
      MvPowerSeries.coeff a (U : RowRing S) =
        if Real.log (index S a) < Real.log L then MvPowerSeries.coeff a B else 0 := by
  refine ⟨inversePrefix hs ⌈L⌉₊ 1 B,fun a => ?_⟩
  rw [MvPolynomial.coeff_coe,prefixCoefficient hs _ (by decide : 0 < (1:ℕ)),mul_one]
  have iff : index S a < ⌈L⌉₊ ↔ Real.log (index S a) < Real.log L :=
    Nat.lt_ceil.trans (Real.log_lt_log_iff (by exact_mod_cast indexPos hs a) positive).symm
  exact if_congr iff rfl rfl

/-- The actual series with reduced denominator D has the claimed
polynomial boundary decomposition at a band whose width pays for D.
The cutoff is the prefix at the multiplicative lower endpoint L. -/
theorem logarithmicOperatorBoundary {S : Alphabet} {J : Type} [Fintype J]
    (hs : PrimeSet S) (D A : MvPolynomial S K) (B : RowRing S)
    (identity : (A : RowRing S) = (D : RowRing S)*B)
    (L C W : ℝ) (positive : 0 < L) (hC : 0 < C) (hW : 0 ≤ W)
    (maxWeight : ∀ p : S, Real.log (p.val : ℝ) ≤ W)
    (payD : W*D.totalDegree ≤ Real.log C)
    (payA : W*A.totalDegree ≤ Real.log L+Real.log C)
    (region : J → (S →₀ ℕ) → Prop)
    (cover : ∀ a, L ≤ (index S a : ℝ) → (index S a : ℝ) ≤ C*L →
      MvPowerSeries.coeff a B ≠ 0 → ∃ j, region j a) :
    ∃ (U : MvPolynomial S K) (Q : J → MvPolynomial S K), A = D*U+∑ j, Q j ∧
      (∀ j a, a ∈ (Q j).support → ∃ d b, d+b = a ∧ d ∈ D.support ∧
        MvPowerSeries.coeff b B ≠ 0 ∧ L ≤ (index S b : ℝ) ∧ (index S b : ℝ) ≤ C*L ∧ region j b) ∧
      (∀ j k, j ≠ k → Disjoint (Q j).support (Q k).support) := by
  classical
  obtain ⟨U,hu⟩ := logarithmicBandPrefix hs L positive B
  obtain ⟨nonneg,add⟩ := logarithmicBandWeight hs
  have capD (a : S →₀ ℕ) (nz : MvPowerSeries.coeff a (D : RowRing S) ≠ 0) :
      Real.log (index S a) ≤ Real.log C :=
    (bandWidthFromDegree hs D W hW maxWeight a (MvPolynomial.mem_support_iff.mpr
      (by simpa only [MvPolynomial.coeff_coe] using nz))).trans payD
  have capA (a : S →₀ ℕ) (nz : MvPowerSeries.coeff a (A : RowRing S) ≠ 0) :
      Real.log (index S a) ≤ Real.log L+Real.log C :=
    (bandWidthFromDegree hs A W hW maxWeight a (MvPolynomial.mem_support_iff.mpr
      (by simpa only [MvPolynomial.coeff_coe] using nz))).trans payA
  have slab (a : S →₀ ℕ) :
      Real.log L ≤ Real.log (index S a) ∧ Real.log (index S a) ≤ Real.log L + Real.log C ↔
        L ≤ (index S a : ℝ) ∧ (index S a : ℝ) ≤ C*L := by
    have ind : 0 < (index S a : ℝ) := by exact_mod_cast indexPos hs a
    rw [← Real.log_mul positive.ne' hC.ne',mul_comm L C,
      Real.log_le_log_iff positive ind,Real.log_le_log_iff ind (mul_pos hC positive)]
  obtain ⟨Q,hQ,shape,disjoint⟩ :=
    groupBandRemainder (D : RowRing S) (A : RowRing S) (U : RowRing S) B (A-D*U)
      (by
        change MvPolynomial.coeToMvPowerSeries.ringHom (A-D*U) =
          MvPolynomial.coeToMvPowerSeries.ringHom A -
            MvPolynomial.coeToMvPowerSeries.ringHom D * MvPolynomial.coeToMvPowerSeries.ringHom U
        simp only [map_sub,map_mul]) (fun a => Real.log (index S a))
      add (Real.log L) (Real.log C) nonneg identity hu capA capD region (fun a lo hi hn =>
        cover a ((slab a).mp ⟨lo,hi⟩).1 ((slab a).mp ⟨lo,hi⟩).2 hn)
  refine ⟨U,Q,?_,?_,disjoint⟩
  · rw [← hQ]; ring
  · intro j a ha
    obtain ⟨_,d,b,rfl,nd,nb,lo,hi,reg⟩ := shape j a ha
    exact ⟨d,b,rfl,MvPolynomial.mem_support_iff.mpr
      (by simpa only [MvPolynomial.coeff_coe] using nd),nb,
      ((slab b).mp ⟨lo,hi⟩).1,((slab b).mp ⟨lo,hi⟩).2,reg⟩

/-- A group in a scaled ball has a monomial minimum in the same ball,
and removing it costs at most the scaled coordinate diameter times
the number of coordinates. -/
theorem removeMonomialInBandBall {S : Type} [Fintype S] (P : MvPolynomial S K)
    (occupied : P.support.Nonempty) (T ε : ℝ) (positive : 0 < T) (small : 0 ≤ ε)
    (v : S → ℝ)
    (contained : ∀ a ∈ P.support, dist (fun p => (a p : ℝ)/T) v ≤ ε) :
    ∃ (m : S →₀ ℕ) (Q : MvPolynomial S K),
      dist (fun p => (m p : ℝ)/T) v ≤ ε ∧
      P = MvPolynomial.monomial m 1 * Q ∧ Q.totalDegree ≤ Fintype.card S * ⌈2*ε*T⌉₊ := by
  classical
  have coord (a : S →₀ ℕ) (ha : a ∈ P.support) (p : S) :
      |(a p : ℝ)/T-v p| ≤ ε := by
    have d := (dist_pi_le_iff small).mp (contained a ha) p
    simpa only [Real.dist_eq] using d
  have dia (a : S →₀ ℕ) (ha : a ∈ P.support)
      (b : S →₀ ℕ) (hb : b ∈ P.support) (p : S) :
      a p ≤ b p + ⌈2*ε*T⌉₊ := by
    have ha' := (abs_le.mp (coord a ha p)).2
    have hb' := (abs_le.mp (coord b hb p)).1
    have diff : ((a p : ℝ)-(b p : ℝ))/T ≤ 2*ε := by
      rw [sub_div]; linarith
    have real := (div_le_iff₀ positive).mp diff
    have ceil := Nat.le_ceil (2*ε*T)
    exact_mod_cast (show (a p : ℝ) ≤ (b p : ℝ) + (⌈2*ε*T⌉₊ : ℝ) by linarith)
  obtain ⟨m,Q,attained,_,hQ,deg⟩ := removeBandMinimum P occupied ⌈2*ε*T⌉₊ dia
  refine ⟨m,Q,?_,hQ,deg⟩
  apply (dist_pi_le_iff small).mpr
  intro p
  obtain ⟨a,ha,e⟩ := attained p
  change dist ((m p : ℝ)/T) (v p) ≤ ε
  rw [← e,Real.dist_eq]
  exact coord a ha p

end ArticleI.Manuscript
