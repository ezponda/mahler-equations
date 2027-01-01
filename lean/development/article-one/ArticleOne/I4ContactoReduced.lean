import ArticleOne.I4ContactoRay
open ArticleI MvPolynomial Finset Real
open scoped Classical
namespace I4Contacto
noncomputable section
variable {S : Alphabet} {L : Labels} {ι : Type} [Fintype ι]

lemma lowCancel (x : S) (n : ℕ) (V P Q : MvPolynomial S K)
    (low : ∀ b : Expn S, b x < n → ((1-X x*V)*P).coeff b = ((1-X x*V)*Q).coeff b)
    (b : Expn S) (lo : b x < n) : P.coeff b = Q.coeff b := by
  have inv : sectionSum x V n * (1-X x*V) = 1-(X x*V)^n := by
    unfold sectionSum
    linear_combination -geom_sum_mul (X x*V) n
  have h := lowMul x n (sectionSum x V n) _ _ low b lo
  rwa [← mul_assoc,← mul_assoc,inv,mul_pow,sub_mul,sub_mul,one_mul,one_mul,
    mul_assoc,mul_assoc,coeff_sub,coeff_sub,powSilent x n _ b lo,powSilent x n _ b lo,
    sub_zero,sub_zero] at h

def RayCertificate (x : S) (W : WeightFn S) (H : ℕ) (D N : MvPolynomial S K) : Prop :=
  ∃ (V P Q A C R : MvPolynomial S K) (v : Expn S),
    D = (1-X x*V)*P ∧ N = (1-X x*V)*Q ∧
    peak W P 0 ∧ peak W P v ∧ 0 < v x ∧ (∀ i, peak W P i → i x ≤ v x) ∧
    R ≠ 0 ∧ (∀ b ∈ R.support, b x = 0) ∧ A*Q+C*P = R ∧
    v x + degreeOf x C ≤ H ∧ v x + degreeOf x A ≤ H ∧ ∀ j, degreeOf j A ≤ H

theorem reducedDetect (x : S) (W : WeightFn S) (u : Expn S)
    (inj : ∀ a b, W a = W b → a x = b x → a = b) (wu : W u = 0) (px : 0 < u x)
    (U : MvPolynomial S K) (N : ι → L → MvPolynomial S K) (w : ι → K) (a : L)
    {k H : ℕ} (hk : H < k)
    (cert : RayCertificate x W H (1-X x*U) (∑ i, w i • N i a)) :
    ∃ b : Expn S, index S (u.erase x)^(k-(H+H)) ∣ index S b ∧ b x < k*u x ∧
      (∑ i, w i • packet x U (k*u x) (N i) a).coeff b ≠ 0 := by
  obtain ⟨V,P,Q,A,C,R,v,d,e,o,t,pv,maxi,nz,flat,bez,hc,ha,deg⟩ := cert
  let B := ∑ i, w i • packet x U (k*u x) (N i) a
  have low (b : Expn S) (lo : b x < k*u x) : (P*B).coeff b = Q.coeff b := by
    apply lowCancel x _ V _ _ _ b lo
    intro z l
    rw [← mul_assoc,← d,← e]
    unfold B
    rw [Finset.mul_sum,coeff_sum,coeff_sum]
    apply sum_congr rfl
    intro i _
    rw [mul_smul_comm,coeff_smul,coeff_smul,lowPacket x _ U (N i) a z l]
  obtain ⟨b,hb,lo,big,i,hi,r,_,eq⟩ := edgeCoordinate W x P B Q A C R inj o t pv maxi
    nz flat bez (hc.trans_lt (hk.trans_le (Nat.le_mul_of_pos_right _ px))) low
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
  have bound : (k-H)*u x ≤ i x+b x := by
    rw [Nat.sub_mul]
    have := Nat.le_mul_of_pos_right H px
    omega
  have t' : (k-H)*u j ≤ i j+b j := by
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

theorem certifiedRayTest (hs : PrimeSet S) (x : S) (u : Expn S) (r : ℝ)
    (slope : log x.val < r) (wu : logWeight hs x r u = 0) (px : 0 < u x)
    (U : MvPolynomial S K) (N : ι → L → MvPolynomial S K) (f : ι → Series)
    (cone : ∀ b ∈ (1-X x*U).support, logWeight hs x r b ≤ 0)
    (H : ℕ) (cert : ∀ w : ι → K, (∃ i, w i ≠ 0) →
      ∃ a : L, RayCertificate x (logWeight hs x r) H (1-X x*U) (∑ i, w i • N i a)) :
    ∃ B M : ℕ, ∀ k ≥ B,
      ∀ g : Rot x.val, IsPrimitiveRoot (rootVal x.val g) (x.val^(k*u x)) →
      (∀ i, increment (f i) g = increment (expression S L (packet x U (k*u x) (N i))) g) →
      ∀ D, 2*D < index S u ^ (k-B) → D < index S u ^ (k-M) →
        rowTestZ D (fun i => increment (f i) g) := by
  obtain ⟨B,M,test⟩ := rayTest hs x u r slope wu px U N f cone (H+H)
  refine ⟨max B (H+1),M,?_⟩
  intro k hk g prim inc D big gap
  obtain ⟨kb,kh⟩ := max_le_iff.mp hk
  apply test k kb g prim inc _ D _ gap
  · intro w hw
    obtain ⟨a,c⟩ := cert w hw
    exact ⟨a,reducedDetect x _ u (logInject hs x r) wu px U N w a kh c⟩
  · exact big.trans_le (Nat.pow_le_pow_right (indexPos hs u) (by omega))
