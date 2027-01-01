import ArticleOne.I4BaseBox
import ConvexSupport
noncomputable section
namespace I4Base
open ArticleI ArticleI.ConvexSupport MvPolynomial Finset
open scoped Classical Pointwise
variable {S : Alphabet}
abbrev Region (S : Alphabet) := Finset (S →₀ ℕ)

def Erode (C : Region S) (D : MvPolynomial S K) : Region S :=
  C.filter fun a => ∀ b ∈ D.support, a+b ∈ C

def Saturated (C : Region S) := ∀ a, realIndex a ∈
  convexHull ℝ (realIndex '' (C : Set (S →₀ ℕ))) → a ∈ C

theorem convexErosion {C : Region S} (sat : Saturated C) {D : MvPolynomial S K}
    (unit : constantCoeff D = 1) (Q : MvPolynomial S K) :
    (Q * D).support ⊆ C ↔ Q.support ⊆ Erode C D := by
  constructor
  · intro h a ha
    have t := fun b hb => translateInside Q D C h sat ha (b := b) hb
    have o : 0 ∈ D.support := by rw [mem_support_iff,← constantCoeff_eq,unit]; exact one_ne_zero
    exact mem_filter.mpr ⟨by simpa using t 0 o,t⟩
  · intro h a ha
    obtain ⟨u,hu,v,hv,rfl⟩ := Finset.mem_add.mp (support_mul Q D ha)
    exact (mem_filter.mp (h hu)).2 v hv

def encodeRegion (C : Region S) : (C → K) →ₗ[K] MvPolynomial S K where
  toFun c := ∑ a : C, monomial a.val (c a)
  map_add' c d := by simp [Finset.sum_add_distrib]
  map_smul' k c := by simp only [Pi.smul_apply,RingHom.id_apply,Finset.smul_sum,map_smul]

theorem readRegion {C : Region S} (c : C → K) (a : C) :
    (encodeRegion C c).coeff a.val = c a := by
  change (∑ b : C, monomial b.val (c b)).coeff _ = _
  rw [coeff_sum,Finset.sum_eq_single_of_mem a (mem_univ _)]
  · simp [coeff_monomial]
  · intro b _ h
    simp [coeff_monomial,show b.val ≠ a.val from fun e => h (Subtype.ext e)]

theorem encodeInjective (C : Region S) : Function.Injective (encodeRegion C) := by
  intro c d h
  funext a
  rw [← readRegion c a,h,readRegion]

theorem encodeSupport {C : Region S} (c : C → K) : (encodeRegion C c).support ⊆ C := by
  intro a ha
  change a ∈ (∑ b : C, monomial b.val (c b)).support at ha
  rw [mem_support_iff,coeff_sum] at ha
  obtain ⟨b,_,h⟩ := exists_ne_zero_of_sum_ne_zero ha
  by_contra e
  simp [coeff_monomial,show b.val ≠ a from fun t => e (t ▸ b.property)] at h

theorem decode {C : Region S} {Q : MvPolynomial S K} (h : Q.support ⊆ C) :
    encodeRegion C (fun a => Q.coeff a.val) = Q := by
  apply MvPolynomial.ext
  intro a
  by_cases e : a ∈ C
  · exact readRegion (fun b : C => Q.coeff b.val) ⟨a,e⟩
  · rw [notMem_support_iff.mp (fun t => e (encodeSupport _ t)),
      notMem_support_iff.mp (fun t => e (h t))]

def rowMap (C : Region S) (D : MvPolynomial S K) : (Erode C D → K) →ₗ[K] (C → K) where
  toFun c a := (encodeRegion _ c * D).coeff a.val
  map_add' c d := by ext; simp [add_mul]
  map_smul' k c := by ext; simp

theorem rowRead {C : Region S} (sat : Saturated C) {D : MvPolynomial S K}
    (u : constantCoeff D = 1) (c : Erode C D → K) :
    encodeRegion C (rowMap C D c) = encodeRegion _ c * D :=
  decode ((convexErosion sat u _).mpr (encodeSupport c))

theorem rowInj {C : Region S} (sat : Saturated C) {D : MvPolynomial S K}
    (u : constantCoeff D = 1) : Function.Injective (rowMap C D) := by
  intro c d h
  have nz : D ≠ 0 := fun e => by simp [e] at u
  apply encodeInjective
  apply mul_right_cancel₀ nz
  rw [← rowRead sat u,h,rowRead sat u]

theorem rowRange {C : Region S} (sat : Saturated C) {D : MvPolynomial S K}
    (u : constantCoeff D = 1) (v : C → K) :
    v ∈ LinearMap.range (rowMap C D) ↔ D ∣ encodeRegion C v := by
  constructor
  · rintro ⟨c,rfl⟩
    rw [rowRead sat u]
    exact dvd_mul_left _ _
  · rintro ⟨Q,h⟩
    rw [mul_comm] at h
    have sub := (convexErosion sat u Q).mp (by rw [← h]; exact encodeSupport v)
    refine ⟨fun a => Q.coeff a.val,encodeInjective C ?_⟩
    rw [rowRead sat u,decode sub,h]

end I4Base
