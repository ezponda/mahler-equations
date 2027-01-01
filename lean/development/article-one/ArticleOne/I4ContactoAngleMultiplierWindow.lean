import ArticleOne.I4ContactoAngleRayKernel
import ArticleOne.I4ContactoAngleWeightedFejer
open Real Finset
open scoped Classical
namespace I4Contacto.Angles
noncomputable section

def signedNonresonance {ι : Type} [Fintype ι] (R : ι → ℕ) (C : ℕ) (δ θ : ℝ) :=
  ∀ (h : ℤ) (c : ι → ℤ), h ≠ 0 → h.natAbs ≤ C → (∀ i, (c i).natAbs ≤ C) →
    δ < circleDistance ((h+∑ i, c i*(R i:ℤ):ℤ)*θ)

theorem multiplierWindow {ι : Type} [Fintype ι] (R : ι → ℕ) (θ : ℝ)
    {m r n k H C : ℕ} (hm : 0 < m) (hr : 0 < r) (hn : 0 < n) (hk : 0 < k)
    {δ τ η : ℝ} (pδ : 0 < δ) (pτ : 0 < τ)
    (freq : r*m ≤ C) (twist : H*k ≤ C) (near : 8*(k:ℝ)*η ≤ 1) (room : 8*H ≤ k)
    (gap : signedNonresonance R C δ θ)
    (mass : 1/n + 4*((1/(2*(m:ℝ)*τ))^(2*r)+4*(H:ℝ)*(1/(2*(n:ℝ)*δ))) <
      ((r*m:ℕ):ℝ)⁻¹ ^ Fintype.card ι) :
    ∃ l : ℕ, 0 < l ∧ l ≤ n ∧
      (∀ i, circleDistance ((l:ℝ)*θ*R i) ≤ τ) ∧
      (∀ h : ℕ, 0 < h → h ≤ H → η < circleDistance ((l:ℝ)*((h:ℝ)*θ))) := by
  let W (l : ℕ) := rayWeight m r R θ l
  let A := forwardRealMean n W
  let s := (1/(2*(m:ℝ)*τ))^(2*r)
  let e := 1/(2*(n:ℝ)*δ)
  let U (h : Fin H) (l : ℕ) := W l * fejer k (l*((h.val+1:ℕ)*θ))
  have pW (l : ℕ) : 0 ≤ W l := fejerProduct_nonneg _ _ _
  have ps : 0 ≤ s := by unfold s; positivity
  have pe : 0 ≤ e := by unfold e; positivity
  have bound (h : Fin H) : forwardRealMean n (U h) ≤ (k:ℝ)⁻¹*A+e := by
    refine weightedFejerMean hk W _ e pe ?_
    intro a b ab
    let j : ℤ := ((a.val:ℤ)-b.val)*(h.val+1:ℕ)
    have jn : j ≠ 0 := by
      apply mul_ne_zero
      · intro same
        have eq : a = b := Fin.ext (by omega)
        exact ab eq
      · exact_mod_cast (Nat.succ_ne_zero h.val)
    have jb : j.natAbs ≤ C := by
      dsimp only [j]
      rw [Int.natAbs_mul,Int.natAbs_natCast]
      exact (Nat.mul_le_mul (by omega) (Nat.succ_le_of_lt h.isLt)).trans
        ((Nat.mul_comm k H).trans_le twist)
    have ang (l : ℕ) :
        (((a.val:ℝ)-b.val)*((l:ℝ)*((h.val+1:ℕ)*θ))) = (l:ℝ)*j*θ := by
      dsimp only [j]
      push_cast
      ring
    simp_rw [ang]
    refine fejerTwist hm hn (replicatedRays r R) θ j pδ (fun u v => ?_)
    let c (i : ι) := (rayCount u i:ℤ)-rayCount v i
    have cb (i : ι) : (c i).natAbs ≤ C := by
      have u' := rayCount_lt hm hr u i
      have v' := rayCount_lt hm hr v i
      dsimp only [c]
      omega
    have eq : j+productFrequency (replicatedRays r R) u-productFrequency (replicatedRays r R) v =
        j+∑ i, c i*(R i:ℤ) := by
      rw [rayFrequency,rayFrequency,add_sub_assoc,← sum_sub_distrib]
      simp only [c,sub_mul]
    rw [eq]
    exact (gap j c jn jb cb).le
  by_contra! none
  have point (l : ℕ) (hl : 0 < l) (ln : l ≤ n) : W l ≤ s+4*∑ h : Fin H, U h l := by
    by_cases bad : ∃ i, τ < circleDistance ((l:ℝ)*θ*R i)
    · apply (rayWeight_gap hm R θ l pτ (show ∃ i, τ ≤ circleDistance ((l:ℝ)*θ*R i) from
          bad.imp (fun _ z => z.le))).trans
      exact le_add_of_nonneg_right (by
        exact mul_nonneg (by norm_num) (sum_nonneg fun h _ => mul_nonneg (pW _) (fejer_nonneg _ _)))
    have fail : ∃ h : ℕ, 0 < h ∧ h ≤ H ∧ circleDistance ((l:ℝ)*((h:ℝ)*θ)) ≤ η := by
      exact none l hl ln (fun i => le_of_not_gt (fun z => bad ⟨i,z⟩))
    obtain ⟨h,hp,hh,b⟩ := fail
    let j : Fin H := ⟨h-1,by omega⟩
    have eq : j.val+1 = h := by dsimp [j]; omega
    have maj : (1/4:ℝ) ≤ fejer k (l*((h:ℝ)*θ)) := by
      exact fejer_near hk ((mul_le_mul_of_nonneg_left b (by positivity)).trans near)
    have ge : W l ≤ 4*U j l := by
      have p := mul_le_mul_of_nonneg_left maj (pW l)
      dsimp only [U]
      rw [eq]
      linarith
    have q : U j l ≤ ∑ j : Fin H, U j l :=
      single_le_sum (f:=fun i => U i l) (fun i _ => mul_nonneg (pW l) (fejer_nonneg _ _)) (mem_univ j)
    exact ge.trans ((mul_le_mul_of_nonneg_left q (by norm_num)).trans (le_add_of_nonneg_left ps))
  have av :
      forwardRealMean n (fun l => s+4*∑ h : Fin H, U h l) =
        s+4*∑ h : Fin H, forwardRealMean n (U h) := by
    simp only [forwardRealMean,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_sum]
    rw [sum_comm (s:=(univ : Finset (Fin n))) (t:=(univ : Finset (Fin H)))]
    have nz : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    field_simp [nz]
  have aa := forwardRealMean_mono (n:=n) point
  rw [av] at aa
  have a := (show A ≤ s+4*∑ h : Fin H, forwardRealMean n (U h) from aa).trans
    (add_le_add_right (mul_le_mul_of_nonneg_left (sum_le_sum (fun h _ => bound h)) (by norm_num : (0:ℝ) ≤ 4)) s)
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at a
  have pA : 0 ≤ A := mul_nonneg (by positivity) (sum_nonneg fun l _ => pW _)
  have ko : 4*(H:ℝ)*(k:ℝ)⁻¹ ≤ 1/2 := by
    rw [← div_eq_mul_inv,div_le_iff₀ (by exact_mod_cast hk : (0:ℝ)<k)]
    have le : 8*(H:ℝ) ≤ k := by exact_mod_cast room
    linarith
  have fin : A ≤ 2*(s+4*(H:ℝ)*e) := by
    nlinarith only [a,mul_le_mul_of_nonneg_right ko pA]
  have lo := rayWeight_mass hm hr hn R θ
  exact mass.not_ge (lo.trans (show 1/(n:ℝ)+2*A ≤ 1/n+4*(s+4*(H:ℝ)*e) by linarith))
