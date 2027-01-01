import ArticleOne.I4BaseSurvival
noncomputable section
namespace I4Base.Reduction
open NumberField Finset Real Filter I4Dispersa ArticleI
open scoped NumberField Classical
variable {K : Type} [Field K] [NumberField K] {a : ℕ}

def Cover (x : Away K a) (L : ℝ) :=
  ∃ y : 𝓞 K, x = algebraMap (𝓞 K) (Away K a) y ∧
    ∀ τ : K →ₐ[ℚ] ℂ, ‖τ y‖ ≤ L

variable {x z : Away K a} {L T : ℝ}

theorem Cover.mono (h : Cover x L) (le : L ≤ T) : Cover x T := by
  obtain ⟨y,e,b⟩ := h
  exact ⟨y,e,fun τ => (b τ).trans le⟩

theorem coverZero (l : 0 ≤ L) : Cover (0 : Away K a) L :=
  ⟨0,by simp,fun τ => by simpa using l⟩

theorem Cover.mul (h : Cover x L) (t : Cover z T) : Cover (x*z) (L*T) := by
  obtain ⟨y,rfl,b⟩ := h
  obtain ⟨w,rfl,c⟩ := t
  refine ⟨y*w,(map_mul _ _ _).symm,fun τ => ?_⟩
  change ‖τ ((y:K) * (w:K))‖ ≤ _
  rw [map_mul,norm_mul]
  exact mul_le_mul (b τ) (c τ) (norm_nonneg _) ((norm_nonneg _).trans (b τ))

theorem Cover.add (h : Cover x L) (t : Cover z T) : Cover (x+z) (L+T) := by
  obtain ⟨y,rfl,b⟩ := h
  obtain ⟨w,rfl,c⟩ := t
  refine ⟨y+w,(map_add _ _ _).symm,fun τ => ?_⟩
  change ‖τ ((y:K) + (w:K))‖ ≤ _
  rw [map_add]
  exact (norm_add_le _ _).trans (add_le_add (b τ) (c τ))

theorem coverSum {ι : Type} (s : Finset ι) (f : ι → Away K a)
    (h : ∀ i ∈ s, Cover (f i) L) : Cover (∑ i ∈ s, f i) (s.card*L) := by
  induction s using Finset.induction_on with
  | empty => simp; exact coverZero le_rfl
  | @insert i s hi ih =>
    rw [sum_insert hi,card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm _ L]
    exact (h i (mem_insert_self _ _)).add (ih fun j t => h j (mem_insert_of_mem t))

theorem coverPow (u n : ℕ) :
    Cover (((a:Away K a)^u)^n) (((a:ℝ)^u)^n) := by
  refine ⟨((a:𝓞 K)^u)^n,by simp,fun τ => ?_⟩
  simp

theorem coverOne (x : Away K a) :
    ∃ (u : ℕ) (L : ℝ), 1 ≤ L ∧ Cover ((a:Away K a)^u*x) L := by
  obtain ⟨n,y,e⟩ := IsLocalization.Away.surj (a : 𝓞 K) x
  rw [map_natCast,mul_comm] at e
  let f := fun τ : K →ₐ[ℚ] ℂ => ‖τ y‖
  exact ⟨n,1 + ∑ τ, f τ,le_add_of_nonneg_right (sum_nonneg fun _ _ => norm_nonneg _),
    y,e,fun τ => (single_le_sum (f := f) (fun _ _ => norm_nonneg _) (mem_univ τ)).trans
      (le_add_of_nonneg_left zero_le_one)⟩

theorem finiteCover (s : Finset (Away K a)) (ha : 0 < a) :
    ∃ (u : ℕ) (L : ℝ), 1 ≤ L ∧ ∀ x ∈ s, Cover ((a:Away K a)^u*x) L := by
  choose v l hl t using (coverOne (K := K) (a := a))
  let u := s.sup v
  let f := fun x => (a:ℝ)^(u-v x)*l x
  have pos (x) : 0 ≤ f x := mul_nonneg (by positivity) (zero_le_one.trans (hl x))
  refine ⟨u,1+∑ x ∈ s, f x, le_add_of_nonneg_right (sum_nonneg fun x _ => pos x),?_⟩
  intro x hx
  have w := (coverPow (K := K) (a := a) (u-v x) 1).mul (t x)
  rw [pow_one,pow_one,← mul_assoc,← pow_add,Nat.sub_add_cancel (Finset.le_sup (f := v) hx)] at w
  exact w.mono ((single_le_sum (f := f) (fun x _ => pos x) hx).trans
    (le_add_of_nonneg_left zero_le_one))
end I4Base.Reduction
