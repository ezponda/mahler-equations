import ArticleOne.I4ContactoAngleDissectReplace
open Real MeasureTheory Set Filter Topology
open scoped ENNReal
namespace I4Contacto.Angles
noncomputable section

lemma copyCost {κ α : Type} (N : κ → Triangle) (U : α → Triangle) {Q s : ℝ} (pQ : 0 < Q)
    (pn : ∀ j, 0 < (N j).leg) (pu : ∀ i, 0 < (U i).leg)
    (sn : Summable fun j => (N j).leg^s) (su : Summable fun i => (U i).leg^s) :
    (Summable fun x : κ × α => (copyTriangle (N x.1) Q (U x.2)).leg^s) ∧
    (∑' x : κ × α, (copyTriangle (N x.1) Q (U x.2)).leg^s) =
      ((∑' j, (N j).leg^s)/Q^s)*(∑' i, (U i).leg^s) := by
  let f := fun j => (N j).leg^s / Q^s
  let h := fun i => (U i).leg^s
  have a : ∀ j, 0 ≤ f j := fun j => div_nonneg (rpow_nonneg (pn j).le _) (rpow_nonneg pQ.le _)
  have b : ∀ i, 0 ≤ h i := fun i => rpow_nonneg (pu i).le _
  have sf : Summable f := sn.div_const _
  have prod := sf.mul_of_nonneg su a b
  have eq (z : κ × α) : (copyTriangle (N z.1) Q (U z.2)).leg^s = f z.1*h z.2 := by
    unfold copyTriangle f h
    rw [mul_rpow (div_nonneg (pn z.1).le pQ.le) (pu z.2).le,div_rpow (pn z.1).le pQ.le]
  simp_rw [eq]
  refine ⟨prod,?_⟩
  rw [prod.tsum_prod]
  simp_rw [su.tsum_mul_left]
  rw [sf.tsum_mul_right]
  unfold f
  simp_rw [div_eq_mul_inv]
  rw [sn.tsum_mul_right]

theorem dissectSharp {ι κ : Type} [Countable ι] [Countable κ] {P : ι → Triangle}
    {N : κ → Triangle} {R g : ℝ} (pR : 0 < R) (pg : 0 < g) (hg : g < 1)
    (entropy : (2:ℝ)^(2-g)=3) (ds : Dissection P N R)
    (sp : Summable fun i => (P i).leg^(2-g)) (sn : Summable fun j => (N j).leg^(2-g)) :
    R^(2-g) ≤ ∑' j, (N j).leg^(2-g) := by
  let s := 2-g
  let cost := ∑' j, (N j).leg^s
  let ratio := cost/R^s
  have p := rpow_pos_of_pos pR s
  by_contra! h
  have lo : 0 ≤ ratio := div_nonneg (tsum_nonneg (fun j => rpow_nonneg (ds.nl j).le _)) p.le
  have hi : ratio < 1 := (div_lt_iff₀ p).mpr (by simpa [cost,s] using h)
  have gen (n : ℕ) :
      ∃ (I J : Type) (_ : Countable I) (_ : Countable J) (U : I → Triangle) (V : J → Triangle),
        Dissection U V R ∧ (Summable fun i => (U i).leg^s) ∧
        (Summable fun j => (V j).leg^s) ∧ (∑' j, (V j).leg^s) = cost*ratio^n := by
    induction n with
    | zero => exact ⟨ι,κ,inferInstance,inferInstance,P,N,ds,sp,sn,by simp [cost]⟩
    | succ n ih =>
      obtain ⟨I,J,iI,iJ,U,V,du,su,sv,e⟩ := ih
      have ⟨u,_⟩ := copyCost V P pR du.nl ds.pl sv sp
      obtain ⟨v,f⟩ := copyCost V N pR du.nl ds.nl sv sn
      refine ⟨I ⊕ (J × ι),J × κ,inferInstance,inferInstance,
        replacePositive U V R P,replaceNegative V R N,replaceDissection du ds pR,
        Summable.sum _ su u,v,?_⟩
      change (∑' z : J × κ, (copyTriangle (V z.1) R (N z.2)).leg^s) = _
      rw [f,e,pow_succ]
      unfold ratio
      ring
  let C := 2+2*g/(1-g)
  have tends : Tendsto (fun n : ℕ => C*cost*ratio^n) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one lo hi).const_mul (C*cost)
  obtain ⟨n,hn⟩ := (tends.eventually (gt_mem_nhds p)).exists
  obtain ⟨I,J,iI,iJ,U,V,d,hu,hv,e⟩ := gen n
  have a := dissectLower pR pg hg entropy d hu hv
  change R^s ≤ C*(∑' j, (V j).leg^s) at a
  rw [e,← mul_assoc] at a
  exact hn.not_ge a
