import ArticleOne.I4ContactoSlope
open ArticleI MvPolynomial Real
open scoped Classical
namespace I4Contacto
noncomputable section
variable {S : Alphabet} {L : Labels} {ι : Type} [Fintype ι]

theorem intervalTest (hs : PrimeSet S) (x : S) (u : Expn S) (r : ℝ)
    (slope : log x.val < r) (wu : logWeight hs x r u = 0) (px : 0 < u x)
    (U : MvPolynomial S K) (N : ι → L → MvPolynomial S K) (f : ι → Series)
    (cone : ∀ b ∈ (1-X x*U).support, logWeight hs x r b ≤ 0)
    (J : ℕ) :
    ∃ B M : ℕ, ∀ k ≥ B, ∀ n ≤ k*u x,
      let T := fun i => packet x U (n) (N i)
      ∀ g : Rot x.val, IsPrimitiveRoot (rootVal x.val g) (x.val^(n)) →
      (∀ i, increment (f i) g = increment (expression S L (T i)) g) →
      (∀ w : ι → K, (∃ i, w i ≠ 0) →
        ∃ (a : L) (b : S →₀ ℕ), index S (u.erase x)^(k-J) ∣ index S b ∧ b x < n ∧
          (∑ i, w i • T i a).coeff b ≠ 0) →
      ∀ D, 2*D < index S u ^ (k-B) → D < index S u ^ (k-M) →
        rowTestZ D (fun i => increment (f i) g) := by
  obtain ⟨A,C,pa,_,all⟩ := supportCone x U _ N rfl (by rw [sub_sub_cancel]; exact dvd_mul_right _ _)
    (logWeight hs x r) cone (logInject hs x r) u wu
  obtain ⟨H,hh,cap⟩ := finiteUpper L (fun l => log (level l))
  obtain ⟨B,M,jb,sc⟩ := commonScales hs x u r A C H slope wu pa px J
  refine ⟨B,M,?_⟩
  intro k hk n upper T g prim inc detect D big gap
  let q := index S (u.erase x)^(k-J)
  have cp := ((offAxis hs x u).2.pow_right (k-J)).symm
  have qn : q ≠ 0 := pow_ne_zero _ (indexPos hs _).ne'
  have loc (z : Col T) : Located hs x u r A C (k*u x) z.2.2.val := by
    have mem := z.2.2.property
    have a := all (n) z.1 z.2.1 z.2.2.val mem
    refine ⟨?_,a.1,a.2⟩
    have e := mem_support_iff.mp mem
    unfold T packet at e
    rw [cutCoeff] at e
    exact lt_of_lt_of_le (by_contradiction fun v => e (ite_eq_right v)) upper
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

theorem intervalDetect (x : S) (W : WeightFn S) (u : Expn S)
    (inj : ∀ a b, W a = W b → a x = b x → a = b) (wu : W u = 0) (px : 0 < u x)
    (U : MvPolynomial S K) (N : ι → L → MvPolynomial S K) (w : ι → K) (a : L)
    {k H n : ℕ} (hk : H+1 < k) (lower : (k-1)*u x ≤ n)
    (cert : RayCertificate x W H (1-X x*U) (∑ i, w i • N i a)) :
    ∃ b : Expn S, index S (u.erase x)^(k-(H+1+H)) ∣ index S b ∧ b x < n ∧
      (∑ i, w i • packet x U (n) (N i) a).coeff b ≠ 0 := by
  obtain ⟨V,P,Q,A,C,R,v,d,e,o,t,pv,maxi,nz,flat,bez,hc,ha,deg⟩ := cert
  let B := ∑ i, w i • packet x U (n) (N i) a
  have low (b : Expn S) (lo : b x < n) : (P*B).coeff b = Q.coeff b := by
    apply lowCancel x _ V _ _ _ b lo
    intro z l
    rw [← mul_assoc,← d,← e]
    unfold B
    rw [Finset.mul_sum,coeff_sum,coeff_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [mul_smul_comm,coeff_smul,coeff_smul,lowPacket x _ U (N i) a z l]
  obtain ⟨b,hb,lo,big,i,hi,r,_,eq⟩ := edgeCoordinate W x P B Q A C R inj o t pv maxi
    nz flat bez (hc.trans_lt (lt_of_lt_of_le (show H < k-1 by omega) ((Nat.le_mul_of_pos_right _ px).trans lower))) low
  refine ⟨b,?_,lo,mem_support_iff.mp hb⟩
  have wv : W v = 0 := by simpa using le_antisymm (o.2 _ t.1) (t.2 _ o.1)
  have wt := congrArg W eq
  simp only [map_nsmul,map_add,wv,smul_zero,add_zero,nsmul_eq_mul] at wt
  have wr := mul_left_cancel₀ (show (v x : ℝ) ≠ 0 by exact_mod_cast pv.ne') wt
  have eq' : (u x) • (i+b) = (u x) • r + ((i+b) x) • u := by
    apply inj
    · simp only [map_nsmul,map_add,wu,smul_zero,add_zero] at *
      exact congrArg (fun z : ℝ => (u x) • z) wr
    · have h := DFunLike.congr_fun eq x
      simp only [Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul] at h ⊢
      rw [mul_comm (i x+b x)] at h ⊢
      have : r x = 0 := (Nat.mul_eq_zero.mp (show v x*r x = 0 by omega)).resolve_left pv.ne'
      simp [this]
  rw [← powerIndex]
  apply indexDiv
  intro j
  have h := DFunLike.congr_fun eq' j
  simp only [Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul] at h
  have bound : (k-(H+1))*u x ≤ i x+b x := by
    rw [Nat.add_comm H 1,← Nat.sub_sub,Nat.sub_mul]
    have := Nat.le_mul_of_pos_right H px
    omega
  have t' : (k-(H+1))*u j ≤ i j+b j := by
    apply Nat.le_of_mul_le_mul_left _ px
    rw [← mul_assoc,mul_comm (u x)]
    exact (Nat.mul_le_mul_right _ bound).trans (by omega)
  rw [Finsupp.smul_apply,smul_eq_mul]
  by_cases je : j = x
  · simp [je]
  rw [Finsupp.erase_ne je,← Nat.sub_sub,Nat.sub_mul]
  by_cases z : u j = 0
  · simp [z]
  have := Nat.le_mul_of_pos_right H (Nat.pos_of_ne_zero z)
  have := (monomial_le_degreeOf j hi).trans (deg j)
  omega
