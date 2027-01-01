import Exact.SectionSlope

/-! A single elimination for the entire family. Pseudo-division uses
only leading coefficients and does not specialize any variable. -/
noncomputable section
namespace ArticleI
open Polynomial
open scoped Classical
variable {R : Type} [CommRing R] [IsDomain R]

theorem pseudoMinimum (J : Ideal R[X]) {G : R[X]} (ng : G ≠ 0) (hg : G ∈ J)
    (low : ∀ F ∈ J, F ≠ 0 → G.natDegree ≤ F.natDegree)
    (F : R[X]) (hf : F ∈ J) : ∃ c : R, c ≠ 0 ∧ G ∣ C c*F := by
  by_cases z : F = 0
  · exact ⟨1,one_ne_zero,by simp [z]⟩
  have le := low F hf z
  let r := F.natDegree - G.natDegree
  let H := C G.leadingCoeff*F - C F.leadingCoeff*(G*X^r)
  have nz := leadingCoeff_ne_zero.mpr ng
  have nf := leadingCoeff_ne_zero.mpr z
  have h1 := mul_ne_zero (C_ne_zero.mpr nz) z
  have h2 := mul_ne_zero (C_ne_zero.mpr nf) (mul_ne_zero ng (pow_ne_zero r X_ne_zero))
  have hd : H.degree < F.degree := by
    have e : (C G.leadingCoeff*F).degree = F.degree := by rw [degree_C_mul nz]
    conv_rhs => rw [← e]
    apply degree_sub_lt_left _ h1
    · rw [leadingCoeff_mul,leadingCoeff_mul,leadingCoeff_C,leadingCoeff_C,
        leadingCoeff_mul_X_pow,mul_comm]
    rw [e,degree_eq_natDegree z,degree_eq_natDegree h2,natDegree_mul (C_ne_zero.mpr nf) (mul_ne_zero ng (pow_ne_zero r X_ne_zero)),natDegree_C,zero_add,natDegree_mul_X_pow r ng,Nat.add_sub_of_le le]
  have hm : H ∈ J := J.sub_mem (J.mul_mem_left _ hf)
    (J.mul_mem_left _ (J.mul_mem_right _ hg))
  by_cases zh : H = 0
  · refine ⟨G.leadingCoeff,nz,?_⟩
    rw [show C G.leadingCoeff*F = _ from sub_eq_zero.mp zh]
    exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  have lt : H.natDegree < F.natDegree := by
    rw [degree_eq_natDegree zh,degree_eq_natDegree z] at hd
    exact WithBot.coe_lt_coe.mp hd
  obtain ⟨c,nc,d⟩ := pseudoMinimum J ng hg low H hm
  refine ⟨c*G.leadingCoeff,mul_ne_zero nc nz,?_⟩
  rw [map_mul,mul_assoc]
  have add := dvd_add d (dvd_mul_of_dvd_right
    (dvd_mul_of_dvd_right (dvd_mul_right G (X^r)) (C F.leadingCoeff)) (C c))
  rwa [← mul_add,show H+C F.leadingCoeff*(G*X^r)=C G.leadingCoeff*F by
    unfold H;rw [sub_add_cancel]] at add
termination_by F.natDegree

theorem eliminationMinimum {ι : Type} [Fintype ι] (J : Ideal R[X])
    {D : R[X]} (nd : D ≠ 0) (hd : D ∈ J) {A : ι → R[X]} (ha : ∀ i, A i ∈ J)
    (least : ∀ B, (∀ i, D ∣ B*A i) → D ∣ B) :
    ∃ G ∈ J, G ≠ 0 ∧ G.natDegree = 0 := by
  have ex : ∃ n : ℕ, ∃ F ∈ J, F ≠ 0 ∧ F.natDegree = n := ⟨_,D,hd,nd,rfl⟩
  obtain ⟨G,hg,ng,deg⟩ := Nat.find_spec ex
  have low (F) (h : F ∈ J) (z : F ≠ 0) : G.natDegree ≤ F.natDegree := by
    rw [deg]
    exact Nat.find_min' ex ⟨F,h,z,rfl⟩
  obtain ⟨c,nc,B,e⟩ := pseudoMinimum J ng hg low D hd
  choose b nb div using fun i => pseudoMinimum J ng hg low (A i) (ha i)
  let t := ∏ i, b i
  have nt : t ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => nb i)
  have cl : D ∣ C t*B := by
    apply least
    intro i
    have d : G ∣ C t*A i := (div i).trans
      (mul_dvd_mul_right (map_dvd C (Finset.dvd_prod_of_mem b (Finset.mem_univ i))) _)
    obtain ⟨U,u⟩ := d
    rw [mul_right_comm,u,mul_right_comm G,← e]
    exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have v : G ∣ C (t*c) := by
    apply (mul_dvd_mul_iff_right nd).mp
    rw [map_mul,mul_assoc,e,mul_left_comm]
    exact mul_dvd_mul_left _ cl
  refine ⟨G,hg,ng,?_⟩
  have m := natDegree_le_of_dvd v (C_ne_zero.mpr (mul_ne_zero nt nc))
  simpa only [natDegree_C,Nat.le_zero] using m

theorem sectionBezout {T : Alphabet} {ι : Type} [Fintype ι] {L : Labels}
    (x : T) {D : MvPolynomial T K} (sec : MvPolynomial.X x ∣ 1-D)
    {A : ι → L → MvPolynomial T K}
    (least : ∀ B, (∀ i j, D ∣ B*A i j) → D ∣ B)
    (J : Ideal (MvPolynomial T K)) (hd : D ∈ J) (ha : ∀ i j, A i j ∈ J) :
    ∃ G ∈ J, G ≠ 0 ∧ ∀ a ∈ G.support, a x = 0 := by
  let e := (MvPolynomial.renameEquiv K (Equiv.optionSubtypeNe x).symm).trans
    (MvPolynomial.optionEquivLeft K {b : T // b ≠ x})
  let I := Ideal.comap e.symm J
  have nz : D ≠ 0 := by
    intro z
    have d := (sectionPositive x sec).1
    rw [z,map_zero] at d
    exact zero_ne_one d
  have mem (P : MvPolynomial T K) (m : P ∈ J) : e P ∈ I := by
    unfold I
    rw [Ideal.mem_comap,e.symm_apply_apply]
    exact m
  have red (B) (b : ∀ i : ι × L, e D ∣ B*e (A i.1 i.2)) : e D ∣ B := by
    apply (map_dvd_iff e.symm).mp
    rw [e.symm_apply_apply]
    apply least
    intro i j
    simpa only [map_mul,e.symm_apply_apply] using (map_dvd e.symm (b (i,j)))
  obtain ⟨G,mg,ng,d⟩ := eliminationMinimum I
    ((map_ne_zero_iff e e.injective).mpr nz) (mem D hd)
    (A:=fun i : ι × L => e (A i.1 i.2)) (fun i => mem _ (ha _ _)) red
  refine ⟨e.symm G,mg,(map_ne_zero_iff e.symm e.symm.injective).mpr ng,?_⟩
  have deg : MvPolynomial.degreeOf x (e.symm G) = 0 := by
    rw [MvPolynomial.degreeOf_eq_natDegree]
    change (e (e.symm G)).natDegree = 0
    rw [e.apply_symm_apply,d]
  intro a ha'
  by_contra v
  exact MvPolynomial.mem_vars_iff_degreeOf_ne_zero.mp
    ((MvPolynomial.mem_vars_iff_mem_support _).mpr ⟨a,ha',Finsupp.mem_support_iff.mpr v⟩) deg
end ArticleI
