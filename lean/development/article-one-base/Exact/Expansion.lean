import Exact.Characters
import Exact.Pascal

/-! Primitive character expansion on all positive residue classes, including
the zero class and imprimitive levels. -/
noncomputable section
namespace ArticleI
open PowerSeries DirichletCharacter

def seedSpace : Submodule K Series := Submodule.span K
  {f | ∃ d : ℕ, 0 < d ∧ ∃ a : Option Label, f = V d (seed (seedSequence a))}

theorem seedMem (a : Option Label) : seed (seedSequence a) ∈ seedSpace :=
  Submodule.subset_span ⟨1,Nat.one_pos,a,(Vone _).symm⟩

theorem dilateMem {d : ℕ} (hd : 0 < d) {f : Series} (hf : f ∈ seedSpace) :
    V d f ∈ seedSpace := by
  induction hf using Submodule.span_induction with
  | mem f h =>
    obtain ⟨e,he,a,rfl⟩ := h
    exact Submodule.subset_span ⟨d*e,Nat.mul_pos hd he,a,Vcompose hd.ne' he.ne' _⟩
  | zero => simp [Vexpand hd.ne']
  | add x y _ _ hx hy =>
    rw [Vexpand hd.ne',map_add,← Vexpand,← Vexpand]
    exact seedSpace.add_mem hx hy
  | smul a x _ hx =>
    rw [Vexpand hd.ne',map_smul,← Vexpand]
    exact seedSpace.smul_mem a hx

def masked (c : ℕ →* K) (s : Finset ℕ) : Series := mk fun n =>
  if n ≠ 0 ∧ ∀ p ∈ s, ¬p ∣ n then c n else 0

theorem maskStep (c : ℕ →* K) {s : Finset ℕ} (hs : PrimeSet s)
    {p : ℕ} (hp : Nat.Prime p) (h : p ∉ s) :
    masked c (insert p s) = masked c s - c p • V p (masked c s) := by
  apply PowerSeries.ext
  intro n
  by_cases hn : p ∣ n
  · obtain ⟨m,rfl⟩ := hn
    have e : (∀ q ∈ s, ¬q ∣ p*m) ↔ ∀ q ∈ s, ¬q ∣ m := by
      apply forall_congr'
      intro q
      apply forall_congr'
      intro hq
      have nd : ¬q ∣ p := fun d => h (((Nat.prime_dvd_prime_iff_eq (hs _ hq) hp).mp d) ▸ hq)
      simp [(hs _ hq).dvd_mul,nd]
    simp only [masked,V,coeff_mk,map_sub,map_smul,smul_eq_mul,if_pos (dvd_mul_right p m),Nat.mul_div_cancel_left _ hp.pos]
    simp [e,hp.ne_zero,mul_ite]
  · simp [masked,V,hn]

theorem maskMem (a : Option Label) {s : Finset ℕ} (hs : PrimeSet s) :
    masked (seedSequence a) s ∈ seedSpace := by
  induction s using Finset.induction_on with
  | empty =>
    have e : masked (seedSequence a) ∅ = seed (seedSequence a) := by
      ext n
      simp [masked,seed]
    rw [e]
    exact seedMem a
  | @insert p s h ih =>
    have hp := hs p (Finset.mem_insert_self _ _)
    have ht : PrimeSet s := fun q hq => hs q (Finset.mem_insert_of_mem hq)
    rw [maskStep _ ht hp h]
    exact seedSpace.sub_mem (ih ht) (seedSpace.smul_mem _ (dilateMem hp.pos (ih ht)))

variable {M : ℕ} [NeZero M]

def weighted (χ : DirichletCharacter K M) (k : ℕ) : Series :=
  mk fun n => if n = 0 then 0 else (n:K)^k * χ (n : ZMod M)

theorem weightedMem (χ : DirichletCharacter K M) (k : ℕ) : weighted χ k ∈ seedSpace := by
  let a : Label := ⟨χ.conductor,Nat.pos_of_ne_zero χ.conductor_ne_zero,
    χ.primitiveCharacter,χ.primitiveCharacter_isPrimitive,k⟩
  suffices weighted χ k = masked (seedSequence (some a)) M.primeFactors by
    rw [this]
    exact maskMem _ (fun _ h => (Nat.mem_primeFactors.mp h).1)
  apply PowerSeries.ext
  intro n
  by_cases hz : n = 0
  · simp [weighted,masked,hz]
  by_cases h : n.Coprime M
  · have u (p) (hp : p ∈ M.primeFactors) : ¬p ∣ n := fun hn =>
      (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,(Nat.mem_primeFactors.mp hp).1,hn,
        (Nat.mem_primeFactors.mp hp).2.1⟩) h
    have e := χ.primitiveCharacter_apply_of_isCoprime (Nat.isCoprime_iff_coprime.mpr h)
    simp only [Int.cast_natCast] at e
    rw [weighted,masked,coeff_mk,coeff_mk,if_neg hz,if_pos ⟨hz,u⟩]
    simp [seedSequence,labelValue,a,e]
  · obtain ⟨p,hp,hn,hm⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
    have hn' : ¬ (∀ q ∈ M.primeFactors, ¬q ∣ n) :=
      fun f => f p (Nat.mem_primeFactors.mpr ⟨hp,hm,NeZero.ne _⟩) hn
    have e := (χ.apply_eq_zero_iff n).mpr (mt Nat.isCoprime_iff_coprime.mp h)
    simp only [Int.cast_natCast] at e
    rw [weighted,masked,coeff_mk,coeff_mk,if_neg hz,if_neg (fun x => hn' x.2),e,mul_zero]

def progression (M a k : ℕ) : Series := mk fun n =>
  if n ≠ 0 ∧ a ≡ n [MOD M] then (n:K)^k else 0

theorem enoughK (n : ℕ) [NeZero n] : HasEnoughRootsOfUnity K n where
  prim := by
    let w := Complex.exp (2 * Real.pi * Complex.I / n)
    have h : IsPrimitiveRoot w n := Complex.isPrimitiveRoot_exp n (NeZero.ne _)
    have alg : IsAlgebraic ℚ w := by
      refine ⟨Polynomial.X^n - 1,?_,by simp [h.pow_eq_one]⟩
      intro e
      have g := congrArg (Polynomial.eval (0:ℚ)) e
      simp [zero_pow (NeZero.ne n)] at g
    let v : K := ⟨w,mem_algebraicClosure_iff.mpr alg⟩
    exact ⟨v,IsPrimitiveRoot.of_map_of_injective (show IsPrimitiveRoot (embed v) n from h)
      embed.injective⟩
  cyc := rootsOfUnity.isCyclic _ _

theorem unitProgression {a : ℕ} (ha : a.Coprime M) (k : ℕ) :
    progression M a k ∈ seedSpace := by
  classical
  let : NeZero (Monoid.exponent (ZMod M)ˣ) := ⟨Monoid.exponent_ne_zero_of_finite⟩
  let := enoughK (Monoid.exponent (ZMod M)ˣ)
  have ht : (M.totient : K) ≠ 0 := Nat.cast_ne_zero.mpr
    (Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne _))).ne'
  let u := (a : ZMod M)
  have hu : IsUnit u := (ZMod.isUnit_iff_coprime _ _).mpr ha
  suffices progression M a k = (M.totient:K)⁻¹ •
      ∑ χ : DirichletCharacter K M, χ u⁻¹ • weighted χ k by
    rw [this]
    exact seedSpace.smul_mem _ (Submodule.sum_mem _ (fun χ _ =>
      seedSpace.smul_mem _ (weightedMem χ k)))
  apply PowerSeries.ext
  intro n
  by_cases h : n = 0
  · simp [progression,weighted,h]
  have e := sum_char_inv_mul_char_eq K hu (n : ZMod M)
  simp only [progression,coeff_mk,map_smul,map_sum,smul_eq_mul,weighted,h,if_false,
    ne_eq,not_false_eq_true,true_and]
  simp_rw [← mul_assoc, mul_right_comm _ ((n:K)^k),← Finset.sum_mul,e]
  unfold u
  simp only [ZMod.natCast_eq_natCast_iff]
  split <;> simp [ht]

theorem progressionMem (a k : ℕ) : progression M a k ∈ seedSpace := by
  let d := a.gcd M
  have hd : 0 < d := Nat.gcd_pos_of_pos_right _ (Nat.pos_of_ne_zero (NeZero.ne _))
  have dm : d * (M / d) = M := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have da : d * (a / d) = a := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have nz : NeZero (M/d) := ⟨fun h => NeZero.ne M (by rw [← dm,h,mul_zero])⟩
  suffices progression M a k = (d:K)^k • V d (progression (M/d) (a/d) k) by
    rw [this]
    exact seedSpace.smul_mem _ (dilateMem hd (unitProgression (Nat.coprime_div_gcd_div_gcd hd) k))
  apply PowerSeries.ext
  intro n
  by_cases hn : d ∣ n
  · obtain ⟨m,rfl⟩ := hn
    have e : a ≡ d*m [MOD M] ↔ a/d ≡ m [MOD M/d] := by
      simpa only [da,dm] using (Nat.ModEq.mul_left_cancel_iff' (a:=a/d) (b:=m) (m:=M/d) hd.ne')
    rw [progression,map_smul,V,coeff_mk,coeff_mk,if_pos (dvd_mul_right _ _),
      Nat.mul_div_cancel_left _ hd,progression,coeff_mk]
    simp [hd.ne',e,mul_pow,mul_ite]
  · have h : ¬ a ≡ n [MOD M] := fun g =>
      hn ((g.dvd_iff (Nat.gcd_dvd_right a M)).mp (Nat.gcd_dvd_left a M))
    simp [progression,V,h,hn]
end ArticleI
