import Exact.BandMap

/-! Exact convolution in the rational weight, including all boundary
terms. No numerator face is assumed to survive cancellation. -/
noncomputable section
namespace ArticleI.Axis
open scoped Classical
open Finset
variable {T : Alphabet} (s : Axis T)

def slice (t : s.Tag) (D : MvPolynomial T K) : Polynomial K :=
  ∑ b ∈ D.support, if s.tag b = t then
    Polynomial.C (D.coeff b) * Polynomial.X^(b s.x) else 0

theorem sliceBound {d : ℕ} (t : s.Tag) (D : MvPolynomial T K)
    (h : ∀ a ∈ D.support, a s.x ≤ d) : (s.slice t D).natDegree ≤ d := by
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro b hb
  split
  · exact Polynomial.natDegree_mul_le.trans (by simpa using h b hb)
  simp

theorem bandOne (t : s.Tag) : s.band t 1 = if t = 0 then 1 else 0 := by
  ext j
  have tz : s.tag 0 = 0 := by ext <;> simp [tag]
  by_cases h : t = 0 ∧ j = 0
  · obtain ⟨rfl,rfl⟩ := h
    have e := s.extract 1 0
    simpa [tz] using e
  have z : PowerSeries.coeff j (s.band t 1) = 0 := by
    by_contra v
    obtain ⟨a,rfl,rfl,nz⟩ := s.locate v
    have eq : a = 0 := by simpa [MvPowerSeries.coeff_one] using nz
    exact h ⟨eq ▸ tz,by simp [eq]⟩
  rw [z]
  split
  next v => simp [PowerSeries.coeff_one,show j ≠ 0 from fun e => h ⟨v,e⟩]
  simp

theorem bandProduct (t : s.Tag) (D : MvPolynomial T K) (U : RowRing T) :
    s.band t ((D : RowRing T) * U) =
      ∑ b ∈ D.support, PowerSeries.C (D.coeff b) * PowerSeries.X^(b s.x) *
        s.band (t-s.tag b) U := by
  have e := congrArg (MvPolynomial.coeToMvPowerSeries.ringHom (R:=K)) D.as_sum
  rw [map_sum] at e
  simp only [MvPolynomial.coeToMvPowerSeries.ringHom_apply,MvPolynomial.coe_monomial] at e
  rw [e,sum_mul,map_sum]
  exact sum_congr rfl fun b _ => s.bandShift _ _ _ _

theorem sliceImage (t : s.Tag) (D : MvPolynomial T K) :
    (s.slice t D : Series) = s.band t (D : RowRing T) := by
  have e := s.bandProduct t D 1
  rw [mul_one] at e
  rw [e]
  change Polynomial.coeToPowerSeries.ringHom (s.slice t D) = _
  rw [slice,map_sum]
  apply sum_congr rfl
  intro b _
  rw [bandOne]
  by_cases h : s.tag b = t
  · simp [h]
  simp [h,sub_eq_zero,Ne.symm h]

def face (D : MvPolynomial T K) (j : ℕ) := s.slice (j,0) D

theorem faceConstant (D : MvPolynomial T K) (sec : MvPolynomial.X s.x ∣ 1-D) :
    s.face D 0 ≠ 0 := by
  intro z
  have e := s.extract (D : RowRing T) 0
  rw [show s.tag 0 = (↑(0:ℕ),0) by ext <;> simp [tag],← sliceImage,← face,z,
    Polynomial.coe_zero,map_zero,MvPolynomial.coeff_coe,← MvPolynomial.constantCoeff_eq,
    (sectionPositive s.x sec).1] at e
  exact zero_ne_one e

theorem weightConvolution (D : MvPolynomial T K)
    (supp : ∀ b ∈ D.support, 0 ≤ (s.tag b).1 ∧ (s.tag b).2 = 0)
    (U : RowRing T) (m : ℤ) (e : s.Outside → ℤ)
    (lo : ∀ t : s.Tag, t.1 < m → s.band t U = 0) (w : ℕ) :
    s.band (m+w,e) ((D : RowRing T)*U) =
      ∑ i ∈ range (w+1), (s.face D (w-i) : Series) * s.band (m+i,e) U := by
  rw [bandProduct]
  simp only [face,slice,← Polynomial.coeToPowerSeries.ringHom_apply,map_sum,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro b hb
  obtain ⟨nn,ze⟩ := supp b hb
  have key (i : ℕ) : s.tag b = (↑(w-i),0) ↔ (s.tag b).1 = ↑(w-i) :=
    ⟨fun h => congrArg Prod.fst h,fun h => Prod.ext h ze⟩
  by_cases h : (s.tag b).1 ≤ w
  · let i := w-(s.tag b).1.toNat
    have hi : i ≤ w := Nat.sub_le _ _
    have ht : s.tag b = (↑(w-i),0) := (key i).mpr (by unfold i;omega)
    rw [sum_eq_single_of_mem i (mem_range.mpr (by omega))]
    · have eq : (m+(w:ℤ),e) - s.tag b = (m+(i:ℤ),e) := by
        rw [ht];apply Prod.ext
        · simp only [Prod.fst_sub];omega
        simp
      rw [eq,if_pos ht]
      simp
    intro j hj ne
    have l := mem_range.mp hj
    rw [if_neg (mt (key j).mp (by unfold i at ne;omega)),map_zero,zero_mul]
  rw [lo _ (by simp only [Prod.fst_sub];omega),mul_zero]
  symm
  apply sum_eq_zero
  intro j _
  rw [if_neg (mt (key j).mp (by omega)),map_zero,zero_mul]
end ArticleI.Axis
