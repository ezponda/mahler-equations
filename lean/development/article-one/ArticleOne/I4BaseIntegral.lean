import ArticleOne.I4BaseSplit
noncomputable section
namespace I4Base.Reduction
open NumberField Finset Real Filter I4Dispersa ArticleI MvPowerSeries
open scoped NumberField Classical
variable {K J : Type} [Field K] [NumberField K] [Fintype J] {S : Alphabet}
    {B : J → MvPowerSeries S K} {a D : ℕ} {C : ℝ}

def Sized (x : K) (C : ℝ) :=
  ∃ y : 𝓞 K, x = (y:K) ∧ ∀ τ : K →ₐ[ℚ] ℂ, ‖τ y‖ ≤ C

theorem Cover.intoSized {x : Away K a} (v : Cover x C) (ha : 0 < a) :
    Sized (into K ha x) C := by
  obtain ⟨y,e,b⟩ := v
  exact ⟨y,by rw [e,intoInt],b⟩

theorem sizedZero (h : 0 ≤ C) : Sized (0:K) C := ⟨0,by simp,fun _ => by simpa using h⟩
theorem sizedNat (D : ℕ) {C : ℝ} (h : (D:ℝ) ≤ C) : Sized (D:K) C :=
  ⟨D,by simp,fun _ => by simpa using h⟩
variable {x y : K} {T : ℝ}
theorem Sized.mul (h : Sized x C) (t : Sized y T) : Sized (x*y) (C*T) := by
  obtain ⟨w,rfl,b⟩ := h
  obtain ⟨v,rfl,c⟩ := t
  refine ⟨w*v,rfl,fun τ => ?_⟩
  change ‖τ ((w:K)*(v:K))‖ ≤ _
  rw [map_mul,norm_mul]
  exact mul_le_mul (b τ) (c τ) (norm_nonneg _) ((norm_nonneg _).trans (b τ))

theorem Sized.add (h : Sized x C) (t : Sized y T) : Sized (x+y) (C+T) := by
  obtain ⟨w,rfl,b⟩ := h
  obtain ⟨v,rfl,c⟩ := t
  refine ⟨w+v,rfl,fun τ => ?_⟩
  change ‖τ ((w:K)+(v:K))‖ ≤ _
  rw [map_add]
  exact (norm_add_le _ _).trans (add_le_add (b τ) (c τ))

theorem Sized.pow (h : Sized x C) (n : ℕ) : Sized (x^n) (C^n) := by
  induction n with
  | zero => simp; exact ⟨1,by simp,by simp⟩
  | succ n ih => rw [pow_succ,pow_succ]; exact ih.mul h

theorem Sized.mono (h : Sized x C) (t : C ≤ T) : Sized x T := by
  obtain ⟨v,hv,b⟩ := h
  exact ⟨v,hv,fun τ => (b τ).trans t⟩

theorem Sized.pad (h : Sized ((D:K)*x) C) (l : (D:ℝ) ≤ C) {n N : ℕ} (e : n ≤ N) :
    Sized ((D:K)^N*x^n) (C^N) := by
  have v := ((sizedNat (K := K) D l).pow (N-n)).mul (h.pow n)
  rw [mul_pow,← mul_assoc,← pow_add,← pow_add,Nat.sub_add_cancel e] at v
  exact v

theorem sizedRange (f : ℕ → K) (N : ℕ) (h : ∀ i < N, Sized (f i) C) :
    Sized (∑ i ∈ range N, f i) (N*C) := by
  induction N with
  | zero => simp; exact sizedZero le_rfl
  | succ n ih =>
    rw [sum_range_succ,Nat.cast_succ,add_mul,one_mul]
    exact (ih (fun i t => h i (by omega))).add (h n (by omega))
end I4Base.Reduction
