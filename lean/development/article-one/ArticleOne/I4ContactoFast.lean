import ArticleOne.I4ContactoLeast
open ArticleI MvPolynomial Finset Real
open scoped Classical
namespace I4Contacto
noncomputable section
variable {S : Alphabet} {L : Labels} {ι : Type} [Fintype ι]
def Slow (x : S) (W : WeightFn S) (P : MvPolynomial S K) :=
  X x ∣ 1-P ∧ ∀ b ∈ P.support, b ≠ 0 → W b < 0

lemma originMem (x : S) (P : MvPolynomial S K) (sec : X x ∣ 1-P) : 0 ∈ P.support := by
  apply mem_support_iff.mpr
  change MvPolynomial.constantCoeff P ≠ 0
  rw [(sectionPositive x sec).1]
  exact one_ne_zero

lemma factorPeak (x : S) (W : WeightFn S) (P F : MvPolynomial S K)
    (inj : ∀ a b, W a = W b → a x = b x → a = b)
    (sp : X x ∣ 1-P) (sf : X x ∣ 1-F)
    (cone : ∀ b ∈ (P*F).support, W b ≤ 0) : peak W P 0 := by
  have p := originMem x P sp
  have f := originMem x F sf
  obtain ⟨_,u,_,hu,h⟩ := extreme W x P (support_nonempty.mp ⟨_,p⟩)
  obtain ⟨_,v,_,hv,g⟩ := extreme W x F (support_nonempty.mp ⟨_,f⟩)
  have e := productPeak W x P F inj hu hv (by
    intro i j hi hj eq
    have := (h i hi).2
    have := (g j hj).2
    omega)
  have t := cone _ (mem_support_iff.mpr e)
  rw [map_add] at t
  refine ⟨p,?_⟩
  intro b hb
  have le := hv.2 _ f
  rw [map_zero] at le ⊢
  linarith [hu.2 _ hb]

theorem fastReduced (x : S) (W : WeightFn S) (D N : MvPolynomial S K)
    (inj : ∀ a b, W a = W b → a x = b x → a = b)
    (sec : X x ∣ 1-D) (cone : ∀ b ∈ D.support, W b ≤ 0)
    (fast : ∀ B, Slow x W B → ¬ D ∣ B*N) : reducedAt x W D N := by
  have nd := support_nonempty.mp (show D.support.Nonempty from ⟨_,originMem x D sec⟩)
  obtain ⟨P,F,d,sp,l,min⟩ := leastSection x nd (fun _ : Unit => N)
    ⟨D,sec,fun _ => dvd_mul_right _ _⟩
  obtain ⟨Q,e⟩ := l ()
  have sf : X x ∣ 1-F := by
    have t := dvd_sub sec (dvd_mul_of_dvd_left sp F)
    rwa [sub_mul,one_mul,← d,sub_sub_sub_cancel_right] at t
  have o := factorPeak x W P F inj sp sf (by rw [← d]; exact cone)
  obtain ⟨_,v,_,r,h⟩ := extreme W x P (support_nonempty.mp ⟨_,o.1⟩)
  have clears : D ∣ P*N := by rw [e,← mul_assoc,← d]; exact dvd_mul_right _ _
  have pv : 0 < v x := by
    by_contra! z
    apply fast P ⟨sp,?_⟩ clears
    intro b hb ne
    apply lt_of_le_of_ne (by simpa using o.2 b hb)
    intro eq
    have t : peak W P b := ⟨hb,fun i hi => (o.2 i hi).trans_eq (by rw [map_zero,eq])⟩
    exact (sectionPositive x sp).2 b hb ne |>.not_ge ((h b t).2.trans z)
  have least (B) (a : P ∣ B*Q) : P ∣ B := by
    apply min
    intro _
    rw [e,d,mul_left_comm,mul_comm P]
    exact mul_dvd_mul_left _ a
  obtain ⟨V,hv⟩ := sf
  have vf : 1-X x*V = F := by rw [← hv,sub_sub_cancel]
  exact ⟨V,P,Q,v,by rw [vf,mul_comm,d],by rw [vf,e],o,r,pv,fun i hi => (h i hi).2,
    leastResultant x P Q sp least⟩
