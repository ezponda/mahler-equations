import ArticleOne.I4ContactoAngleAtlasArea
import ArticleOne.I4ContactoAngleInitial
open Real MeasureTheory Set Finset
open scoped ENNReal Classical
namespace I4Contacto.Angles
noncomputable section

theorem initialFromAreaWithAbscissae {p q : ℕ} (cop : p.Coprime q) (hp : 1 < p) (hq : 1 < q)
    {κ B C : ℝ} (pκ : 0 < κ) (pB : 0 ≤ B) (pC : 1 ≤ C) :
    ∃ (K : ℕ) (lam eta₀ δ : ℝ), 1 < K ∧ 0 < lam ∧ lam < 1 ∧ 0 < eta₀ ∧ 0 < δ ∧
      ∀ {Z Y loss : ℝ} {H n : ℕ}, 1 ≤ Z → log q ≤ κ*Z → log p ≤ κ*Z →
        log p+2*log q ≤ C*Z → n ≤ B*Z → H ≤ exp (3*(C*Z)) →
        let eta := δ*Z^(-(1/beta))
        let t := κ*Z
        let W := t/eta
        let D := K*W
        let a := lam*W
        eta ≤ 1 → eta < eta₀ → 60*(C*Z) ≤ a → 60*(C*Z) ≤ Y-a-W →
        loss+log q ≤ 19*t →
        ∃ m : ℕ, Y ≤ m*log q ∧ m*log q ≤ Y+D+a+W+log q ∧
          ∃ S : Finset ℕ, n < S.card ∧ (∀ i ∈ S, (i:ℝ)*log p ≤ a+W) ∧ ∃ θ : ↥S → ℝ,
          (∀ i, admissible H (exp (-40*(C*Z))) (θ i)) ∧
          ∀ s : ℕ, ((∃ u v : ℕ, p^u ∣ s ∧ q^v ∣ s ∧ m*log q ≤ u*log p+v*log q+loss) ∨
            (∀ i ∈ S, p^i ∣ s)) →
          ∃ E : Finset ↥S, E.card ≤ 1 ∧ ∀ n : ℕ, s ∣ n →
            ∀ δ : ℝ, 0 ≤ δ → n ≤ δ*(q:ℝ)^m → ∀ i ∉ E, near (θ i) n δ := by
  let g := 1-beta
  have pg : 0 < g := sub_pos.mpr betaLtOne
  have hg : g < 1 := by unfold g; linarith [betaPos]
  have entropy : (2:ℝ)^(2-g)=3 := by rw [show 2-g=1+beta by unfold g;ring];exact entropyIdentity
  obtain ⟨K,lam,eta₀,c,k,pLam,lam1,pη,pc,area⟩ := atlasArea pg hg entropy
  have pq : 0 < log q := log_pos (by exact_mod_cast hq)
  obtain ⟨δ,pδ,large⟩ := areaToCount (K:=(K:ℝ)) (lam:=lam) (κ:=κ) (N:=B) (c:=c) (q:=log q)
    (by positivity) pLam.le pκ pB pc pq.le
  refine ⟨K,lam,eta₀,δ,k,pLam,lam1,pη,pδ,?_⟩
  intro Z Y loss H n pZ qt pt PZ nZ cap eta t W D a eW e₀ lo hi room
  have peta : 0 < eta := by unfold eta;positivity
  have pW : 0 < W := by unfold W t;positivity
  let P := log p+2*log q
  have pP : 0 ≤ P := by unfold P; linarith [log_natCast_nonneg p,log_natCast_nonneg q]
  have pCZ : 1 ≤ C*Z := one_le_mul_of_one_le_of_one_le pC pZ
  apply initialWithAbscissae cop hp hq (P:=P) le_rfl pCZ PZ cap lo hi pW.le (by positivity) pt qt room
  intro A _ positive
  have gap : 2*(exp P)^2*((H:ℝ)^2)^2 < exp (20*(C*Z)) := by
    have two : 2 ≤ exp (C*Z) := by linarith [add_one_le_exp (C*Z)]
    have sq : (H:ℝ)^2 ≤ exp (6*(C*Z)) := by
      rw [show 6*(C*Z)=3*(C*Z)+3*(C*Z) by ring,exp_add]
      nlinarith [Nat.cast_nonneg (α:=ℝ) H]
    refine lt_of_le_of_lt (mul_le_mul (mul_le_mul_of_nonneg_right two (sq_nonneg _))
      (pow_le_pow_left₀ (sq_nonneg _) sq 2) (by positivity) (by positivity)) ?_
    simp only [pow_two,← exp_add,exp_lt_exp]
    linarith
  have sep (i) (hi : i ∈ A.s) (j) (hj : j ∈ A.s) (ne : i ≠ j) (x y : ℝ)
      (u : region (A.w i) P (exp (20*(C*Z))) x y)
      (v : region (A.w j) P (exp (20*(C*Z))) x y) : False :=
    ne ((A.eq i hi).symm.trans ((separate cop (by omega) (by omega) _ _ (A.size i hi) (A.size j hj)
      gap u v).trans (A.eq j hj)))
  have eq : eta*W=t := by unfold W; rw [mul_div_cancel₀ _ peta.ne']
  have h := area A (exp_pos _) sep positive Y W eta pW peta eW e₀
  rw [eq] at h
  exact ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (large pZ qt nZ)).trans_le h
theorem initialFromArea {p q : ℕ} (cop : p.Coprime q) (hp : 1 < p) (hq : 1 < q)
    {κ B C : ℝ} (pκ : 0 < κ) (pB : 0 ≤ B) (pC : 1 ≤ C) :
    ∃ (K : ℕ) (lam eta₀ δ : ℝ), 1 < K ∧ 0 < lam ∧ lam < 1 ∧ 0 < eta₀ ∧ 0 < δ ∧
      ∀ {Z Y loss : ℝ} {H n : ℕ}, 1 ≤ Z → log q ≤ κ*Z → log p ≤ κ*Z →
        log p+2*log q ≤ C*Z → n ≤ B*Z → H ≤ exp (3*(C*Z)) →
        let eta := δ*Z^(-(1/beta))
        let t := κ*Z
        let W := t/eta
        let D := K*W
        let a := lam*W
        eta ≤ 1 → eta < eta₀ → 60*(C*Z) ≤ a → 60*(C*Z) ≤ Y-a-W →
        loss+log q ≤ 19*t →
        ∃ m : ℕ, Y ≤ m*log q ∧ m*log q ≤ Y+D+a+W+log q ∧
          ∃ S : Finset ℕ, n < S.card ∧ ∃ θ : ↥S → ℝ,
          (∀ i, admissible H (exp (-40*(C*Z))) (θ i)) ∧
          ∀ s : ℕ, ((∃ u v : ℕ, p^u ∣ s ∧ q^v ∣ s ∧ m*log q ≤ u*log p+v*log q+loss) ∨
            (∀ i ∈ S, p^i ∣ s)) →
          ∃ E : Finset ↥S, E.card ≤ 1 ∧ ∀ n : ℕ, s ∣ n →
            ∀ δ : ℝ, 0 ≤ δ → n ≤ δ*(q:ℝ)^m → ∀ i ∉ E, near (θ i) n δ := by
  obtain ⟨K,lam,eta₀,δ,k,pl,lt,pe,pd,init⟩ := initialFromAreaWithAbscissae cop hp hq pκ pB pC
  refine ⟨K,lam,eta₀,δ,k,pl,lt,pe,pd,?_⟩
  intro Z Y loss H n pZ qt pt PZ nZ cap eta t W D a eW e₀ lo hi room
  obtain ⟨m,l,r,S,c,_,θ,rest⟩ := init pZ qt pt PZ nZ cap eW e₀ lo hi room
  exact ⟨m,l,r,S,c,θ,rest⟩
