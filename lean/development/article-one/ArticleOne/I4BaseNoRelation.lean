import ArticleOne.I4BaseAtScale
noncomputable section
namespace I4Base.First
open ArticleI I4Dispersa I4Base.Reduction Finset Real Filter MvPolynomial Asymptotics
open scoped Classical
variable {K J : Type} [Field K] [NumberField K] [Fintype J] [Nonempty J] {S : Alphabet}
    {B : J → MvPowerSeries S K} {τ : K →+* ℂ} {α : K}

theorem scaleFree (w : Model B) (hs : PrimeSet S) (logs : LogInput S)
    (ind : IndependentClasses B) (nz : α ≠ 0) (disc : ‖τ α‖ < 1) (β : J → K) :
    ∃ (δ A C : ℝ) (p₀ : ℕ) (s : Scheme S p₀), 0 < δ ∧ 1 ≤ A ∧ 0 < C ∧
      ∀ u : ℕ, ∀ᶠ H : ℕ in atTop, ∀ (F : MvPolynomial J K) (l : ℝ), F ≠ 0 →
        F.totalDegree ≤ u → 0 ≤ l → l ≤ H/A →
        (∀ i ∈ F.support, IntegralHouse (F.coeff i) l) →
        exp (-(C*limit H (s.m H) δ)) ≤ ‖eval₂Hom τ (xi B τ α β) F‖ := by
  obtain ⟨p,hp,pr⟩ := Nat.exists_infinite_primes (S.sup id + 1)
  have out : p ∉ S := fun h => (Nat.not_succ_le_self _)
    (hp.trans (le_sup (f := id) h))
  have a : 0 < ‖τ α‖ := norm_pos_iff.mpr ((map_ne_zero τ).mpr nz)
  let κ := -log ‖τ α‖
  have kp : 0 < κ := neg_pos.mpr (log_neg a disc)
  have eq : ‖τ α‖ = exp (-κ) := by rw [show -κ = log ‖τ α‖ by simp [κ],exp_log a]
  let ε := κ/(3*nEmb K+1)
  have ep : 0 < ε := by unfold ε; positivity
  have small : 3*(nEmb K:ℝ)*ε < κ := by
    unfold ε
    rw [← mul_div_assoc,div_lt_iff₀ (by positivity)]
    nlinarith
  obtain ⟨δ,A,C,s,h⟩ := measureScale w hs pr out logs ind ep kp eq small β
  exact ⟨δ,A,C,p,s,h⟩

theorem noRelation (w : Model B) (hs : PrimeSet S) (logs : LogInput S)
    (ind : IndependentClasses B) (nz : α ≠ 0) (disc : ‖τ α‖ < 1) (β : J → K)
    (F : MvPolynomial J K) (ne : F ≠ 0) : eval₂Hom τ (xi B τ α β) F ≠ 0 := by
  obtain ⟨δ,A,C,p,s,_,ap,_,b⟩ := scaleFree w hs logs ind nz disc β
  obtain ⟨D,X,dp,x,h⟩ := finiteSized (F.support.image (fun i => F.coeff i))
  have xp : 1 ≤ X := (show (1:ℝ) ≤ D by exact_mod_cast dp).trans x
  let G := MvPolynomial.C (D:K)*F
  have gn : G ≠ 0 := mul_ne_zero ((map_ne_zero_iff _ (C_injective J K)).mpr
    (Nat.cast_ne_zero.mpr dp.ne')) ne
  have l (i) (t : i ∈ G.support) : IntegralHouse (G.coeff i) (log X) := by
    unfold G at t ⊢
    rw [mem_support_iff,coeff_C_mul] at t
    rw [coeff_C_mul]
    obtain ⟨y,e,w⟩ := h _ (mem_image_of_mem _ (mem_support_iff.mpr (right_ne_zero_of_mul t)))
    exact ⟨y,e.symm,fun σ => by rw [exp_log (zero_lt_one.trans_le xp)]; exact w σ⟩
  obtain ⟨H,z,y⟩ := ((b G.totalDegree).and
    (tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (log X*A)))).exists
  have g := z G (log X) gn le_rfl (log_nonneg xp)
    ((le_div_iff₀ (zero_lt_one.trans_le ap)).mpr y) l
  have q := norm_pos_iff.mp ((exp_pos _).trans_le g)
  unfold G at q
  rw [map_mul] at q
  exact right_ne_zero_of_mul q
end I4Base.First
