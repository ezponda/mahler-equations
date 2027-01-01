import Exact.NormalForm
import Exact.Extreme

/-! The converse direction uses finite differences of weighted periodic
sequences. It also proves that the poles of every polynomial vector are
cyclotomic. -/
noncomputable section
namespace ArticleI
open PowerSeries DirichletCharacter

theorem finiteRegular {g : Series} {j : ℕ} (h : ∀ n ≥ j, coeff n g = 0) (w : ℂ) :
    g ∈ regularSpace w := by
  refine ⟨trunc j g,1,⟨by simp,?_⟩,by simp⟩
  rw [Polynomial.coe_one,one_mul]
  apply PowerSeries.ext
  intro n
  rw [Polynomial.coeff_coe,coeff_trunc]
  split
  · rfl
  · exact h n (by omega)

theorem multiplyRegular (D : Polynomial K) {w : ℂ} {g : Series} (h : g ∈ regularSpace w) :
    g * (D : Series) ∈ regularSpace w := by
  obtain ⟨N,B,⟨h0,hB⟩,nz⟩ := h
  exact ⟨N*D,B,⟨h0,by rw [← mul_assoc,hB,Polynomial.coe_mul]⟩,nz⟩

theorem divideRegular {D : Polynomial K} {w : ℂ} {g : Series}
    (hz : D.eval 0 ≠ 0) (hd : D.eval₂ embed w ≠ 0) (h : g * (D : Series) ∈ regularSpace w) :
    g ∈ regularSpace w := by
  obtain ⟨N,B,⟨h0,hB⟩,nz⟩ := h
  refine ⟨N,B*D,⟨by rw [Polynomial.eval_mul]; exact mul_ne_zero h0 hz,?_⟩,
    by rw [Polynomial.eval₂_mul]; exact mul_ne_zero nz hd⟩
  rw [Polynomial.coe_mul,mul_assoc,mul_comm (D : Series),hB]

variable {M : ℕ}

def lowerWeights (χ : DirichletCharacter K M) (k : ℕ) : Series :=
  ∑ j ∈ Finset.range k, ((M:K)^(k-j) * (k.choose j:K)) • weighted χ j

theorem differenceTail (χ : DirichletCharacter K M) (k n : ℕ) (hn : M < n) :
    coeff n (weighted χ k * (1-X^M) - lowerWeights χ k * X^M) = 0 := by
  obtain ⟨m,rfl⟩ : ∃ m, n = m+1+M := ⟨n-M-1,by omega⟩
  simp only [map_sub,mul_sub,mul_one,coeff_mul_X_pow',lowerWeights,map_sum,map_smul,
    smul_eq_mul,weighted,coeff_mk]
  have lt : M ≤ m+1+M := by omega
  simp only [if_pos lt,Nat.add_sub_cancel,if_neg (show m+1+M ≠ 0 by omega),
    if_neg (show m+1 ≠ 0 by omega),Nat.cast_add,ZMod.natCast_self,add_zero]
  rw [add_pow _ (M:K),Finset.sum_range_succ,add_mul,Finset.sum_mul]
  simp only [Nat.sub_self,pow_zero,mul_one,Nat.choose_self,Nat.cast_one,add_sub_cancel_right]
  apply sub_eq_zero.mpr
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem weightedRegular (χ : DirichletCharacter K M) (hm : 0 < M) (k : ℕ)
    {w : ℂ} (hw : ¬torsionPoint w) : weighted χ k ∈ regularSpace w := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    have low : lowerWeights χ k ∈ regularSpace w :=
      Submodule.sum_mem _ (fun j hj => (regularSpace w).smul_mem _ (ih j (Finset.mem_range.mp hj)))
    apply divideRegular (D:=1-Polynomial.X^M)
    · simp [zero_pow hm.ne']
    · simp only [Polynomial.eval₂_sub,Polynomial.eval₂_one,Polynomial.eval₂_pow,
        Polynomial.eval₂_X]
      exact sub_ne_zero.mpr (fun e => hw ⟨M,hm,e.symm⟩)
    rw [Polynomial.coe_sub,Polynomial.coe_one,Polynomial.coe_pow,Polynomial.coe_X]
    have h := multiplyRegular (Polynomial.X^M) low
    rw [Polynomial.coe_pow,Polynomial.coe_X] at h
    exact (Submodule.sub_mem_iff_left _ h).mp
      (finiteRegular (j:=M+1) (fun n hn => differenceTail χ k n hn) w)

theorem basisRegular (a : Option Label) {w : ℂ} (hw : ¬torsionPoint w) :
    basisSeed a ∈ regularSpace w := by
  cases a with
  | none =>
    rw [basisSeed,seedSequence,impulseSeed]
    exact finiteRegular (j:=2) (fun n hn => by rw [coeff_X];simp [show n ≠ 1 by omega]) w
  | some a =>
    have e : basisSeed (some a) = weighted a.χ a.weight := by
      ext n
      simp [basisSeed,seed,seedSequence,labelValue,weighted]
    rw [e]
    exact weightedRegular a.χ a.positive _ hw

theorem fromRegular {g : Series} (hz : constantCoeff g = 0)
    (h : ∀ w : ℂ, ¬torsionPoint w → g ∈ regularSpace w) : AllowedRHS g := by
  obtain ⟨A,B,u,_⟩ := h 0 (by rintro ⟨m,hm,e⟩; simp [zero_pow hm.ne'] at e)
  obtain ⟨N,D,k,c,_⟩ := reduced u
  apply (reducedPoleTest hz).mpr
  refine ⟨N,D,k,c,?_⟩
  intro w hd hn
  by_contra hb
  exact hn (noRemovedPole k (h w hb) hd)

theorem seedSpaceAllowed {f : Series} (h : f ∈ seedSpace) : AllowedRHS f := by
  induction h using Submodule.span_induction with
  | mem f h =>
    obtain ⟨d,hd,a,rfl⟩ := h
    apply fromRegular
    · simp [V,seed,← coeff_zero_eq_constantCoeff_apply]
    intro w hw
    have hu : ¬torsionPoint (w^d) := by
      rintro ⟨m,hm,e⟩
      exact hw ⟨d*m,Nat.mul_pos hd hm,by rw [pow_mul,e]⟩
    obtain ⟨N,D,g,b⟩ := basisRegular a hu
    refine ⟨_,_,composeRep g hd,?_⟩
    rw [Polynomial.eval₂_comp,Polynomial.eval₂_pow,Polynomial.eval₂_X]
    exact b
  | zero => exact fromRegular (by simp) (fun _ _ => Submodule.zero_mem _)
  | add x y _ _ hx hy =>
    obtain ⟨h,N,D,g,b⟩ := hx
    obtain ⟨k,A,B,l,c⟩ := hy
    exact fromRegular (by simp [h,k]) (fun w hw => (regularSpace w).add_mem
      (show x ∈ regularSpace w from ⟨N,D,g,fun e => hw (b w e)⟩)
      (show y ∈ regularSpace w from ⟨A,B,l,fun e => hw (c w e)⟩))
  | smul a x _ hx =>
    obtain ⟨h,N,D,g,b⟩ := hx
    exact fromRegular (by rw [← coeff_zero_eq_constantCoeff_apply,map_smul,
      coeff_zero_eq_constantCoeff_apply,h,smul_zero]) (fun w hw => (regularSpace w).smul_mem a
      (show x ∈ regularSpace w from ⟨N,D,g,fun e => hw (b w e)⟩))

theorem expressionAllowed {S : Alphabet} (hs : PrimeSet S) {L : Labels}
    (A : L → MvPolynomial S K) : AllowedRHS (expression S L A) := by
  apply seedSpaceAllowed
  apply Submodule.sum_mem
  intro i _
  apply Submodule.sum_mem
  intro a _
  exact seedSpace.smul_mem _ (dilateMem (indexPos hs a) (seedMem _))
end ArticleI
