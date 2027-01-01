import Core.Shape179
import Core.Cost179
noncomputable section
namespace II179
open II150 II156 II159 Finset
open scoped Classical
variable {K L : Type} [Field K] [CharZero K] [NormedField L]
    {l : ℕ} [hp : Fact l.Prime] [NormedAlgebra ℚ_[l] L]
    {j : K →+* L} {I : Type} {G : I → Type}
    {β : Type} [Fintype β] {s : Columns l j G}

open II105 II119
variable (C : Type) [Field C] [Algebra (ZMod l) C]

theorem factor (n : ℕ) (p : Polynomial C) :
    toPoly C n (embed n p) = MvPolynomial.C (p : PowerSeries C) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add,Polynomial.coe_add,hp,hq]
  | monomial k c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial]
    simp [embed,toPoly,Polynomial.coe_C,Polynomial.coe_X]

theorem lemma33 (B J : ℕ) (d : β → ℕ) :
    ∃ c : ℝ, ∀ (s : Columns l j G) (D : Layout s d J) (M N : ℕ),
      (∀ b, ∀ m ∈ D.sites b, 0 < m ∧ m ≤ M ∧ D.height b m ≤ N) →
      ∀ r : ∀ i, Row l j s i, (∀ i, (r i).fits B) →
      s.dim = (∑ b, d b*(J+1)* ∑ m ∈ D.sites b, D.height b m) ∧
      ∃ (Δ : ℕ) (Q : Polynomial C) (P : Fin s.dim → TestPoly C s.dim),
        2 ≤ Δ ∧ Real.log Δ ≤ c*((N:ℝ)+Real.log (2+M)) ∧
        Q.coeff 0 = 1 ∧ Q.natDegree ≤ Δ ∧ (Polynomial.X * Q).natDegree ≤ Δ ∧
        ∀ k, (P k).totalDegree ≤ Δ ∧
          Presents C (r (s.index k).1) (s.index k).2.val Q (P k) ∧ ∀ y : Fin s.dim → PowerSeries C,
          germ y (P k) = algebraMap (Polynomial C) _ Q *
            ((r (s.index k).1).run (redLift l j C) y).coeff (s.index k).2.val := by
  obtain ⟨c,hc⟩ := cost l B (∑ b, d b*(J+1))
  refine ⟨c,?_⟩
  intro s D M N h r fits
  choose q p h0 hd hp' rep using fun k => II159.clear C _ (fits (s.index k).1)
    _ (s.index k).2.isLt
  have bound (i : Fin s.count) : cap l B (s.site i) (s.len i) ≤ cap l B M N := by
    have H := h _ _ (D.enum i).2.2.2.property
    rw [D.len,D.label]
    have hl := hp.out.pos
    unfold cap
    gcongr
    · exact H.2.1
    · exact H.2.2
    · exact H.2.2
  obtain ⟨_,hQ,hX,hP⟩ := common q p (cap l B M N) (fun k =>
    ⟨(h0 k).trans_ne one_ne_zero,(hd k).trans (bound _),(hp' k).trans (bound _)⟩)
  refine ⟨dimension D,delta l B M N s.dim,den q,num q p,by unfold delta;omega,
    hc M N _ (dimBound D M N h),?_,hQ,hX,fun k => ⟨hP k,?_,?_⟩⟩
  · change Polynomial.constantCoeff (∏ i, q i) = 1
    rw [map_prod]
    exact prod_eq_one fun i _ => h0 i
  · have e := rep k
    unfold Presents at *
    rw [num,map_mul,factor,e,den_eq q k,Polynomial.coe_mul,map_mul,mul_assoc]
  · intro y
    have e := II159.evaluated C _ _ _ _ (rep k) y
    have g := germ_factor y (rest q k)
    unfold germ at *
    simp only [num,embed,den_eq q k,map_mul,g,mul_assoc,e]
end II179
