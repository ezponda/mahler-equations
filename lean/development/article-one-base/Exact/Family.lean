import Exact.Rotation

/-! Regular-denominator representations form a K-subspace closed under
all positive dilations, including those outside the denominator alphabet. -/
noncomputable section
namespace ArticleI
open MvPolynomial
variable {S : Alphabet} {p : ℕ}

def family (hs : PrimeSet S) : Submodule K Series where
  carrier := {f | PowerSeries.constantCoeff f = 0 ∧
    ∃ P : MvPolynomial S K, constantCoeff P ≠ 0 ∧ applyOp S P f ∈ seedSpace}
  zero_mem' := by exact ⟨by simp,1,by simp,by simp [opOne]⟩
  add_mem' := by
    rintro f g ⟨u,P,hp,a⟩ ⟨v,Q,hq,b⟩
    refine ⟨by rw [map_add,u,v,add_zero],P*Q,by rw [map_mul];exact mul_ne_zero hp hq,?_⟩
    obtain ⟨l,e⟩ := opLinear hs (P*Q)
    rw [← e,map_add,e,e,opMul hs _ _ v,mul_comm P Q,opMul hs _ _ u]
    exact seedSpace.add_mem (rationalSeedSpace (allowedOp hs Q (seedSpaceAllowed a)))
      (rationalSeedSpace (allowedOp hs P (seedSpaceAllowed b)))
  smul_mem' := by
    rintro c f ⟨u,P,hp,a⟩
    refine ⟨by rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply,map_smul,
      PowerSeries.coeff_zero_eq_constantCoeff_apply,u,smul_zero],P,hp,?_⟩
    obtain ⟨l,e⟩ := opLinear hs P
    rw [← e,map_smul,e]
    exact seedSpace.smul_mem _ a

theorem familyIff (hs : PrimeSet S) (f : Series) : f ∈ family hs ↔ SolutionOn S f := by
  constructor
  · rintro ⟨hz,P,hp,g⟩
    exact ⟨hs,hz,P,fun e => hp (by rw [e,map_zero]),seedSpaceAllowed g⟩
  · intro h
    obtain ⟨q⟩ := preparePrefix h
    exact ⟨h.2.1,q.Q,q.unit,rationalSeedSpace q.rhs⟩

theorem seedsInFamily (hs : PrimeSet S) : seedSpace ≤ family hs := by
  intro f h
  exact ⟨(seedSpaceAllowed h).1,1,by simp,by rw [opOne];exact h⟩

theorem cancelFamily (hs : PrimeSet S) {f : Series} (hz : PowerSeries.constantCoeff f = 0)
    (P : MvPolynomial S K) (hp : constantCoeff P ≠ 0)
    (h : applyOp S P f ∈ family hs) : f ∈ family hs := by
  obtain ⟨_,Q,hq,a⟩ := h
  exact ⟨hz,Q*P,by rw [map_mul];exact mul_ne_zero hq hp,by rw [opMul hs _ _ hz];exact a⟩

theorem opFamily (hs : PrimeSet S) (P : MvPolynomial S K) {f : Series}
    (h : f ∈ family hs) : applyOp S P f ∈ family hs := by
  obtain ⟨z,Q,hq,b⟩ := h
  refine ⟨opNormalized P z,Q,hq,?_⟩
  rw [← opMul hs _ _ z,mul_comm,opMul hs _ _ z]
  exact rationalSeedSpace (allowedOp hs _ (seedSpaceAllowed b))

theorem opCommutes (hs : PrimeSet S) (P : MvPolynomial S K) {d : ℕ} (hd : 0 < d)
    (f : Series) : applyOp S P (V d f) = V d (applyOp S P f) := by
  conv_rhs => rw [Vexpand hd.ne',applyOp,map_sum]
  rw [applyOp]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul,← Vexpand,Vcompose (indexPos hs i).ne' hd.ne',
    Vcompose hd.ne' (indexPos hs i).ne',mul_comm d]

theorem dilationFamily (hs : PrimeSet S) {d : ℕ} (hd : 0 < d) {f : Series}
    (h : f ∈ family hs) : V d f ∈ family hs := by
  obtain ⟨z,Q,hq,b⟩ := h
  refine ⟨?_,Q,hq,?_⟩
  · rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply,V,PowerSeries.coeff_mk]
    simp [PowerSeries.coeff_zero_eq_constantCoeff_apply,z]
  · rw [opCommutes hs _ hd]
    exact dilateMem hd b

theorem rotateSeedSpace (hp : p.Prime) (g : Rot p) {f : Series} (h : f ∈ seedSpace) :
    rotate g f ∈ seedSpace := by
  obtain ⟨z,N,D,hD,cy⟩ := seedSpaceAllowed h
  obtain ⟨m,hm,eg⟩ : ∃ m : ℕ, 0 < m ∧ rootVal p g ^ m = 1 := by
    obtain ⟨j,e⟩ := g.property
    exact ⟨p^j,pow_pos hp.pos j,by
      change g.val.val^(p^j) = 1
      rw [← Units.val_pow_eq_pow_val,e];rfl⟩
  apply rationalSeedSpace
  let X := Polynomial.C (rootVal p g)*Polynomial.X
  refine ⟨?_,N.comp X,D.comp X,⟨by simpa [X,Polynomial.eval_comp] using hD.1,?_⟩,?_⟩
  · rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    change PowerSeries.coeff 0 (PowerSeries.rescale _ f) = 0
    simp [PowerSeries.coeff_rescale,PowerSeries.coeff_zero_eq_constantCoeff_apply,z]
  · unfold X
    rw [← rotatePolynomial,← rotatePolynomial,← hD.2]
    exact (map_mul (PowerSeries.rescale (rootVal p g)) _ _).symm
  · intro w e
    simp only [X,Polynomial.eval₂_comp,Polynomial.eval₂_mul,Polynomial.eval₂_C,
      Polynomial.eval₂_X] at e
    obtain ⟨k,hk,a⟩ := cy _ e
    refine ⟨m*k,Nat.mul_pos hm hk,?_⟩
    have u := congrArg (fun z : ℂ => z^m) a
    change ((embed (rootVal p g)*w)^k)^m = (1:ℂ)^m at u
    rw [← pow_mul,mul_comm k,pow_mul,mul_pow,← map_pow,eg,map_one,one_mul,one_pow] at u
    rwa [pow_mul]
end ArticleI
