import MahlerEquations.ArticleI.ExternalInputs
import ArticleOne.I4DescensoAtoms
import ArticleOne.I4DescensoCommonPlace

namespace I4Descenso
open Finset MvPowerSeries
open scoped Classical
noncomputable section

variable {σ J : Type}

theorem Cost.sub {d B C : ℕ} {a b : ℚ} (ha : Cost d B a) (hb : Cost d C b) :
    Cost d (B+C) (a-b) := by
  obtain ⟨x,hx,bx⟩ := ha
  obtain ⟨y,hy,by'⟩ := hb
  refine ⟨x-y,by rw [Int.cast_sub,hx,hy,mul_sub],?_⟩
  simpa only [Int.sub_eq_add_neg,Int.natAbs_neg] using
    (Int.natAbs_add_le x (-y)).trans (Nat.add_le_add bx (by simpa only [Int.natAbs_neg] using by'))

theorem Cost.scale {d B : ℕ} {x : ℚ} (h : Cost d B x) (m : ℕ) :
    Cost (m*d) (m*B) x := by
  obtain ⟨z,eq,cap⟩ := h
  refine ⟨(m:ℤ)*z,by rw [Int.cast_mul,Int.cast_natCast,eq,Nat.cast_mul,mul_assoc],?_⟩
  simpa only [Int.natAbs_mul,Int.natAbs_natCast] using Nat.mul_le_mul_left m cap

theorem Cost.raise {d B C k n : ℕ} {x : ℚ} (h : Cost (d^k) (B*C^k) x)
    (le : k ≤ n) (dc : d ≤ C) : Cost (d^n) (B*C^n) x := by
  have v := h.scale (d^(n-k))
  rw [← pow_add,Nat.sub_add_cancel le] at v
  apply v.weaken
  calc
    _ ≤ C^(n-k)*(B*C^k) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left dc _)
    _ = _ := by rw [← mul_left_comm,← pow_add,Nat.sub_add_cancel le]

theorem Cost.abs_bound {d B : ℕ} {q : ℚ} (h : Cost d B q) (pos : 0 < d) :
    |q| ≤ B := by
  obtain ⟨z,eq,cap⟩ := h
  have bound : |(z:ℚ)| ≤ B := by rw [← Int.cast_abs,← Nat.cast_natAbs]; exact_mod_cast cap
  rw [eq,abs_mul,abs_of_nonneg (Nat.cast_nonneg d)] at bound
  exact (le_mul_of_one_le_left (abs_nonneg _) (by exact_mod_cast pos)).trans bound

theorem rationalCoeffCost (D N : MvPolynomial σ ℚ) (F : MvPowerSeries σ ℚ)
    (unit : D.coeff 0 = 1) (eq : (D : MvPowerSeries σ ℚ)*F = N)
    (d B C : ℕ) (dc : d ≤ C) (mass : (D.support.card+1)*B ≤ C)
    (hd : ∀ a, Cost d B (D.coeff a)) (hn : ∀ a, Cost d B (N.coeff a)) :
    ∀ a, Cost (d^(a.degree+1)) (C^(a.degree+1)) (coeff a F) := by
  have go (k : ℕ) : ∀ a : σ →₀ ℕ, a.degree = k →
      Cost (d^(k+1)) (C^(k+1)) (coeff a F) := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro a da
      let S := (antidiagonal a).filter (fun x => x.1 ≠ 0 ∧ x.1 ∈ D.support)
      have hdS (x) (hx : x ∈ S) : x.1 + x.2 = a := mem_antidiagonal.mp (mem_filter.mp hx).1
      have count : S.card ≤ D.support.card := by
        apply card_le_card_of_injOn Prod.fst
        · exact fun x hx => (mem_filter.mp hx).2.2
        intro x hx y hy eq
        exact Prod.ext eq (add_left_cancel ((eq ▸ hdS x hx).trans (hdS y hy).symm))
      have total : coeff a F = N.coeff a - ∑ x ∈ S, D.coeff x.1 * coeff x.2 F := by
        have h := congrArg (coeff a) eq
        rw [coeff_mul,MvPolynomial.coeff_coe] at h
        simp only [MvPolynomial.coeff_coe] at h
        have omit_zero : (∑ x ∈ (antidiagonal a).erase (0,a), D.coeff x.1 * coeff x.2 F) =
            ∑ x ∈ S, D.coeff x.1 * coeff x.2 F := by
          symm
          apply sum_subset
          · intro x hx
            have d := mem_filter.mp hx
            exact mem_erase.mpr ⟨fun e => d.2.1 (congrArg Prod.fst e),d.1⟩
          · intro x hx ns
            obtain ⟨ne,mem⟩ := mem_erase.mp hx
            by_cases zero : x.1 = 0
            · exact (ne (Prod.ext zero (by simpa [zero] using mem_antidiagonal.mp mem))).elim
            have nc : x.1 ∉ D.support := fun support => ns (mem_filter.mpr ⟨mem,zero,support⟩)
            rw [MvPolynomial.notMem_support_iff.mp nc,zero_mul]
        rw [← add_sum_erase _ _ (show (0,a) ∈ antidiagonal a by simp),omit_zero] at h
        simp only [unit,one_mul] at h
        exact eq_sub_of_add_eq h
      rw [total]
      have hN : Cost (d^(k+1)) (B*C^k) (N.coeff a) := by
        have h := (hn a).scale (d^k)
        rw [← pow_succ] at h
        exact h.weaken (by rw [mul_comm B]; exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left dc _))
      have hD (x) (hx : x ∈ S) : Cost (d^(k+1)) (B*C^k) (D.coeff x.1 * coeff x.2 F) := by
        have size := congrArg Finsupp.degree (hdS x hx)
        rw [map_add,da] at size
        have pos : 0 < x.1.degree := Nat.pos_of_ne_zero
          (fun e => (mem_filter.mp hx).2.1 ((Finsupp.degree_eq_zero_iff x.1).mp e))
        have small : x.2.degree < k := by omega
        have h := (hd x.1).mul (ih _ small x.2 rfl)
        rw [← pow_succ'] at h
        have grow := h.scale (d^(k-(x.2.degree+1)))
        rw [← pow_add,show k-(x.2.degree+1)+(x.2.degree+1+1) = k+1 by omega] at grow
        apply grow.weaken
        calc
          _ ≤ C^(k-(x.2.degree+1))*(B*C^(x.2.degree+1)) :=
            Nat.mul_le_mul_right _ (Nat.pow_le_pow_left dc _)
          _ = _ := by rw [mul_left_comm,← pow_add,Nat.sub_add_cancel (by omega)]
      apply (hN.sub (Cost.sum _ _ hD)).weaken
      calc
        _ = (S.card+1)*B*C^k := by ring
        _ ≤ C*C^k := Nat.mul_le_mul_right _ ((Nat.mul_le_mul_right _ (Nat.succ_le_succ count)).trans mass)
        _ = _ := (pow_succ' _ _).symm
  intro a
  exact go _ a rfl

theorem finiteCost (s : Finset ℚ) : ∃ d B : ℕ, 0 < d ∧ ∀ x ∈ s, Cost d B x := by
  let d := ∏ x ∈ s, x.den
  have pos : 0 < d := prod_pos fun x _ => x.den_pos
  have base (x : ℚ) : Cost x.den x.num.natAbs x := by
    refine ⟨x.num,?_,le_rfl⟩
    have e := Rat.num_div_den x
    exact (div_eq_iff (Nat.cast_ne_zero.mpr x.den_ne_zero)).mp e |>.trans (mul_comm _ _)
  let b := fun x : ℚ => (d/x.den)*x.num.natAbs
  refine ⟨d,s.sup b,pos,?_⟩
  intro x hx
  have eq : d/x.den*x.den = d := Nat.div_mul_cancel (dvd_prod_of_mem _ hx)
  have read := (base x).scale (d/x.den)
  rw [eq] at read
  exact read.weaken (le_sup (f := b) hx)

theorem polynomialCoeffCosts [Fintype J] (D N : J → MvPolynomial σ ℚ) :
    ∃ d B : ℕ, 0 < d ∧ ∀ j a, Cost d B ((D j).coeff a) ∧ Cost d B ((N j).coeff a) := by
  let t (P : MvPolynomial σ ℚ) := P.support.image P.coeff
  let s := univ.biUnion (fun j => t (D j) ∪ t (N j))
  obtain ⟨d,B,dp,cost⟩ := finiteCost s
  refine ⟨d,B,dp,fun j a => ⟨?_,?_⟩⟩
  · by_cases eq : (D j).coeff a = 0
    · rw [eq]; exact .zero _ _
    exact cost _ (mem_biUnion.mpr ⟨j,mem_univ _,mem_union_left _
      (mem_image.mpr ⟨a,MvPolynomial.mem_support_iff.mpr eq,rfl⟩)⟩)
  · by_cases eq : (N j).coeff a = 0
    · rw [eq]; exact .zero _ _
    exact cost _ (mem_biUnion.mpr ⟨j,mem_univ _,mem_union_right _
      (mem_image.mpr ⟨a,MvPolynomial.mem_support_iff.mpr eq,rfl⟩)⟩)

theorem familyCoeffCosts [Fintype J] (F : J → MvPowerSeries σ ℚ)
    (rational : ∀ j, ∃ d n : MvPolynomial σ ℚ, d.coeff 0 = 1 ∧
      (d : MvPowerSeries σ ℚ)*F j = n) :
    ∃ d C : ℕ, 0 < d ∧ d ≤ C ∧
      ∀ j (a : σ →₀ ℕ), Cost (d^(a.degree+1)) (C^(a.degree+1)) (coeff a (F j)) := by
  choose D N norm eq using rational
  obtain ⟨d,B,pos,bound⟩ := polynomialCoeffCosts D N
  let C := d+(univ.sup (fun j => (D j).support.card)+1)*B
  have dc : d ≤ C := Nat.le_add_right _ _
  refine ⟨d,C,pos,dc,fun j => ?_⟩
  have mass := Nat.mul_le_mul_right B (Nat.succ_le_succ (le_sup (f := fun j => (D j).support.card) (mem_univ j)))
  exact rationalCoeffCost (D j) (N j) (F j) (norm j) (eq j) d B C dc
    (mass.trans (Nat.le_add_left _ _)) (fun a => (bound j a).1) (fun a => (bound j a).2)

open ArticleI in
theorem degreeIndex {S : Alphabet} (hs : PrimeSet S) (a : S →₀ ℕ) :
    2^a.degree ≤ index S a := by
  rw [Finsupp.degree_eq_sum,← prod_pow_eq_pow_sum, index]
  apply prod_le_prod
  intro p _
  exact Nat.pow_le_pow_left (hs p p.property).two_le _

theorem logPowerBound (C X : ℕ) :
    C^(Nat.log 2 (X+2)+1) ≤ (X+2)^(2*C) := by
  let k := Nat.log 2 (X+2)+1
  have two : 2^k ≤ (X+2)^2 := by
    unfold k
    rw [pow_succ',sq]
    exact Nat.mul_le_mul (by omega) (Nat.pow_log_le_self _ (by omega))
  calc
    _ ≤ (2^C)^k := Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := C)).le _
    _ = (2^k)^C := by rw [← pow_mul,← pow_mul,Nat.mul_comm C k]
    _ ≤ _ := by
      rw [pow_mul]
      exact Nat.pow_le_pow_left two C

open ArticleI in
theorem dataRationalGrowth {S : Alphabet} (hs : PrimeSet S) [Fintype J] (A : Data S J)
    (represented : RationalBands.representedWeights S hs A.kind A.c) :
    ∃ p : ℕ, A.WeightBound p := by
  let q := RationalBands.primeIndex S hs
  let F : J → MvPowerSeries S ℚ := fun j =>
    RationalBands.fromWeights q (fun n (_ : Unit) => A.c j n) ()
  have rat (i : J) : ∃ d n : MvPolynomial S ℚ, d.coeff 0 = 1 ∧
      (d : MvPowerSeries S ℚ)*F i = n := by
    obtain ⟨d,n,unit,eq⟩ := (represented i).2 ⟨i,rfl⟩
    exact RationalBands.normalizeDenominator unit eq
  obtain ⟨d,C,dp,dc,cost⟩ := familyCoeffCosts F rat
  refine ⟨2*C,fun X => ?_⟩
  let k := Nat.log 2 (X+2)+1
  have bound : C^k ≤ (X+2)^(2*C) := logPowerBound C X
  refine ⟨d^k,by positivity,(Nat.pow_le_pow_left dc _).trans bound,?_⟩
  intro i s mem
  obtain ⟨range,sp,sm⟩ := mem_filter.mp mem
  obtain ⟨a,as⟩ := indexCovers hs sp sm
  have le : a.degree+1 ≤ k := Nat.succ_le_succ
    ((Nat.le_log_iff_pow_le (by decide) (by omega)).mpr ((degreeIndex hs a).trans (by
      rw [as]
      have := mem_range.mp range
      omega)))
  have read : coeff a (F i) = A.c i s := by
    change A.c i (index S a) = _
    rw [as]
  have h := cost i a
  rw [read,← one_mul (C^(a.degree+1))] at h
  have scaled := h.raise le dc
  rw [one_mul] at scaled
  have abs := (scaled.abs_bound (by positivity)).trans (Nat.cast_le.mpr bound)
  obtain ⟨z,eq,_⟩ := scaled
  exact ⟨abs,z,eq⟩

theorem auxiliarySupply : AuxiliarySupply := by
  intro I _ f mem
  obtain ⟨S,J,fin,A,hs,many,rat,span⟩ := atomCover f mem
  obtain ⟨p,growth⟩ := dataRationalGrowth hs A rat
  exact ⟨⟨S,hs,many,J,A,p,growth,rat,span⟩⟩

open NumberField in
theorem operatorIndependenceAtMarked [ExternalInput.Evertse] {K₀ : Type} [Field K₀] [NumberField K₀]
    (j : K₀ →+* ArticleI.K) (α : K₀) (e : ℕ) (ι : ArticleI.K →+* ℂ)
    (mark : Mark.Condition (ι.comp j) α e) (I : Type) [Fintype I] :
    Rotation.IndependenceFor (I := I) operatorSeries ι (ι (j α)) :=
  independenceAtMarkedOfModels j α e ι mark auxiliarySupply I

open ArticleI NumberField Filter Mesh in
theorem rationalShortMeasure [ExternalInput.Evertse] {K₀ : Type} [Field K₀] [NumberField K₀]
    {S : Alphabet} {α : K₀} [Fintype J] [Nonempty J] (hs : PrimeSet S) (many : 2 ≤ S.card)
    (D : ℕ) (dp : 0 < D) (A : Data S J)
    (weights : RationalBands.representedWeights S hs A.kind A.c)
    (ne : α ≠ 0) (v₀ : InfinitePlace K₀) (lt : v₀ α < 1) :
    ∃ ρ δ m η : ℝ, Parameters S.card D ρ δ m η ∧
      ∀ᶠ H : ℝ in atTop, ∀ P : MvPolynomial J ℤ, P ≠ 0 →
        P.totalDegree ≤ D → heightZ P ≤ H →
        ∃ v : Place K₀, mag v α < 1 ∧
          Real.exp (-(H^Bands.exponent η ρ D)) < observed (input A.columns) P α v := by
  obtain ⟨ρ,δ,m,η,par⟩ := parametersExist S.card D many
  obtain ⟨p,growth⟩ := dataRationalGrowth hs A weights
  obtain ⟨c,cp,rank⟩ := A.rationalBandRank hs weights
  exact ⟨ρ,δ,m,η,par,shortMeasure hs par dp A growth ne v₀ lt cp rank⟩

end
end I4Descenso
