import Core.Main204
noncomputable section
namespace II175
open II106 A152
variable {K L : Type} [Field K] [CharZero K] [NormedField L]
    {l q : ℕ} [hp : Fact l.Prime]
    {I : Type} {G : I → Type} {C : Type} [Field C] [IsAlgClosed C] [CharP C l]
variable [NormedAlgebra ℚ_[l] L] [Algebra (ZMod l) C] [Algebra.IsAlgebraic (ZMod l) C]
variable [Algebra.IsAlgebraic ℚ K] [IsAlgClosed K] [IsAlgClosure ℚ_[l] L]
variable [Algebra K ℂ] [∀ i, Nonempty (G i)]
theorem cor29204 (t : Data l q I G) (N : I → Set (K × K))
    (j : K →+* L) (α : K)


    (hq : 2 ≤ q) (cop : Nat.Coprime q l) (e : Easy C t) :
  0 < ‖algebraMap K ℂ α‖ → ‖algebraMap K ℂ α‖ < 1 →
  (∀ i, ∀ x ∈ N i, ‖j x.1‖ = 1 ∧ ‖j x.2‖ < 1) →
  ∀ F : ∀ b : Block N, G b.1 → Germ K,
  (∀ b g, solves t b.1 b.2.val g (F b g)) →
  let V := valAt (q := q) N α F
  ((∀ b, pivot t N α 0 b) → AlgebraicIndependent K (V 0)) ∧
  ∀ m : ℕ, ∀ z : Fin m → Index q G N, ∀ level : Fin m → ℕ,
    let ok := fun H => ∀ i, level i ≤ H ∧ pivot t N α H (z i).val.1
    let u := fun i => V (level i) (z i)
    (∃ H, ok H) ∧ ∀ H, ok H →
      ∃ (d : ℕ) (e : Fin d ↪ Index q G N) (b : Fin m → K) (M : Matrix (Fin m) (Fin d) K),
        (∀ a, ∃ i, (e a).val.1 = (z i).val.1) ∧
        (∀ i, let R := II105.advance (row t N α) (level i) (z i) (H-level i)
              b i = R.1 ∧ (∀ a, M i a = R.2 (e a)) ∧ ↑R.2.support ⊆ Set.range e) ∧
        II105.AffineFormula M b u (V H ∘ e) ∧ II105.RankFormula M b u :=
  II204.main204 t N j α hq cop (prop28 t hq cop e)
end II175
namespace II177
open II106 II175 Polynomial A152
variable {K L : Type} [Field K] [CharZero K] [NormedField L]
    {l q : ℕ} [hp : Fact l.Prime]
    {I : Type} {G : I → Type} {C : Type} [Field C] [IsAlgClosed C] [CharP C l]
variable [NormedAlgebra ℚ_[l] L] [Algebra (ZMod l) C] [Algebra.IsAlgebraic (ZMod l) C]
variable [Algebra.IsAlgebraic ℚ K] [IsAlgClosed K] [IsAlgClosure ℚ_[l] L]
variable [Algebra K ℂ] [∀ i, Nonempty (G i)]
theorem specialize204 (t : Data l q I G) (x : K × K)
    (j : K →+* L) (α : K)


    (hq : 2 ≤ q) (cop : Nat.Coprime q l) (e : Easy C t)
    (ha : 0 < ‖algebraMap K ℂ α‖) (hz : ‖algebraMap K ℂ α‖ < 1)
    (hx : ‖j x.1‖ = 1 ∧ ‖j x.2‖ < 1)
    (more : ∀ i, t.more i = ∅)
    (long : ∀ i, ∀ n : ℕ, 0 < n → (weight t i x l).eval (α^n) ≠ 0)
    (F : ∀ i, G i → Germ K) (sol : ∀ i g, solves t i x g (F i g)) :
    AlgebraicIndependent K (fun z : Label q G =>
      value α (II105.hassePair 0 0 (F z.1 z.2.1)) z.2.2.1.val z.2.2.2) := by
  have H := (cor29204 (C:=C) t (nodes x) j α hq cop e ha hz
    (by rintro i y (rfl : y = x);exact hx)
    (fun b => F b.1) (by rintro ⟨i,⟨y,h⟩⟩ g;change y = x at h;subst y;exact sol i g)).1
    (longPivot t x α hq more long)
  simpa only [Function.comp_def,valAt,coord,pow_zero,one_mul,value] using
    H.comp (coord x) (coordInj x)
end II177
namespace II177
open II106 II175 Polynomial A152
variable {K L : Type} [Field K] [CharZero K] [NormedField L]
    {l q : ℕ} [hp : Fact l.Prime]
    {I : Type} {G : I → Type} {C : Type} [Field C] [IsAlgClosed C] [CharP C l]
variable [NormedAlgebra ℚ_[l] L] [Algebra (ZMod l) C] [Algebra.IsAlgebraic (ZMod l) C]
variable [Algebra.IsAlgebraic ℚ K] [IsAlgClosed K] [IsAlgClosure ℚ_[l] L]
variable [Algebra K ℂ] [∀ i, Nonempty (G i)]
theorem project204 (t : Data l q I G) (x : K × K)
    (j : K →+* L) (α : K)


    (hq : 2 ≤ q) (cop : Nat.Coprime q l) (e : Easy C t)
    (ha : 0 < ‖algebraMap K ℂ α‖) (hz : ‖algebraMap K ℂ α‖ < 1)
    (hx : ‖j x.1‖ = 1 ∧ ‖j x.2‖ < 1)
    (more : ∀ i, t.more i = ∅)
    (long : ∀ i, ∀ n : ℕ, 0 < n → (weight t i x l).eval (α^n) ≠ 0)
    (p : ∀ i g, t.p i g = X) (a : ∀ i g, t.a i g = 1)
    (f : ∀ i, G i → PowerSeries K)
    (hf : ∀ i g, scalar q l (t.b i g) hq (weight t i x 1) (weight t i x l) (f i g)) :
    AlgebraicIndependent K (fun z : Label q G => value α (f z.1 z.2.1) z.2.2.1.val z.2.2.2) := by
  choose F sol using fun i g => (II107.unique t i x g hq).exists
  have E : (fun i g => II105.hassePair 0 0 (F i g)) = f := by
    funext i g
    exact scalar_unique _ _ _ hq _ _ _ _ (ofSolves t i g x hq (more i) (p i g) (a i g)
      _ (sol i g)) (hf i g)
  rw [← E]
  exact specialize204 (C:=C) t x j α hq cop e ha hz hx more long F sol
end II177
namespace II177
open II106 II175 Polynomial A152
variable {K L : Type} [Field K] [CharZero K] [NormedField L]
    {l q : ℕ} [hp : Fact l.Prime]
    {I : Type} {G : I → Type} {C : Type} [Field C] [IsAlgClosed C] [CharP C l]
variable [NormedAlgebra ℚ_[l] L] [Algebra (ZMod l) C] [Algebra.IsAlgebraic (ZMod l) C]
variable [Algebra.IsAlgebraic ℚ K] [IsAlgClosed K] [IsAlgClosure ℚ_[l] L]
variable [Algebra K ℂ]
include C in
theorem cor11204
    (j : K →+* L) (α : K)


    (hq : 2 ≤ q) (cop : Nat.Coprime q l)
    (ha : 0 < ‖algebraMap K ℂ α‖) (hz : ‖algebraMap K ℂ α‖ < 1)
    (f : PowerSeries K) (hf : scalar q l 1 hq (1-X) 1 f) :
    AlgebraicIndependent K (fun z : {n : ℕ // 0 < n ∧ Nat.Coprime n q} × ℕ =>
      value α f z.1.val z.2) := by
  have B (i : Unit) : weight (universal l q) i ((1,0) : K × K) l = 1 := by
    simp [weight,hp.out.ne_one,universal,exampleData,liftInt,liftP]
  have A (i : Unit) : weight (universal l q) i ((1,0) : K × K) 1 = 1-X := by
    simp [weight,universal,exampleData,liftInt,liftP]
  have H := project204 (C:=C) (universal l q) (1,0) j α hq cop (easyOne C hq cop)
    ha hz (by simp) (fun _ => rfl) (by intros;rw [B];simp)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => f)
    (by intro i g;rw [A,B];exact hf)
  exact H.comp (fun z => ⟨(),(),z⟩) (by intro a b e;simpa using e)
end II177
namespace II177
open II106 II175 Polynomial A152
local instance : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
variable {K L C : Type} [Field K] [CharZero K] [NormedField L] [Field C] [IsAlgClosed C] [CharP C 3]
    [NormedAlgebra ℚ_[3] L] [Algebra (ZMod 3) C] [Algebra.IsAlgebraic (ZMod 3) C]
    [Algebra.IsAlgebraic ℚ K] [IsAlgClosed K] [IsAlgClosure ℚ_[3] L] [Algebra K ℂ]
local instance : Nonempty Exponents := ⟨⟨1,one_pos⟩⟩
include C in
theorem cor12204
    (j : K →+* L) (α : K)


    (ha : 0 < ‖algebraMap K ℂ α‖) (hz : ‖algebraMap K ℂ α‖ < 1)
    (f : Sites → Exponents → PowerSeries K) (hf : familyEq f) :
    AlgebraicIndependent K (fun z : Label 2 (fun _ : Sites => Exponents) =>
      value α (f z.1 z.2.1) z.2.2.1.val z.2.2.2) := by
  have B (i : Sites) : weight many i ((1,3) : K × K) 3 = 1+X^i.val := by
    simp [weight,many,exampleData,liftInt,liftP]
  have A (i : Sites) : weight many i ((1,3) : K × K) 1 =
      (1+2*X)*(∑ r ∈ Finset.range i.val, (X:K[X])^r)^2 := by
    simp [weight,many,exampleData,liftInt,liftP,sigmaP,Polynomial.map_sum,map_ofNat]
    ring
  have h3 : ‖(3:L)‖ < 1 := by
    have h : ‖algebraMap ℚ_[3] L (3:ℚ_[3])‖ < 1 := by
      rw [norm_algebraMap']
      exact Padic.norm_p_lt_one (p := 3)
    simpa only [map_ofNat] using h
  refine project204 (C:=C) many (1,3) j α (by decide) (by decide) (easyMany C)
    ha hz (by simp [map_ofNat,h3]) (fun _ => rfl) ?_
    (fun _ _ => rfl) (fun _ _ => rfl) f ?_
  · intro i n hn
    rw [B,eval_add,eval_one,eval_pow,eval_X]
    intro e
    have hs : (α^n)^i.val = -1 := by linear_combination e
    have h := pow_lt_one₀ (pow_nonneg (norm_nonneg _) n) (pow_lt_one₀ (norm_nonneg _) hz hn.ne') i.property.1.ne'
    rw [← norm_pow,← norm_pow,← map_pow,← map_pow,hs,map_neg,map_one,norm_neg,norm_one] at h
    exact lt_irrefl _ h
  · intro i g
    rw [A,B]
    exact hf i g
include C in
theorem evaluated204
    (j : K →+* L)


    (f : Sites → Exponents → PowerSeries K) (hf : familyEq f) :
    AlgebraicIndependent K (fun z : Sites × Exponents => value ((2:K)/3) (f z.1 z.2) 1 0) := by
  have H := cor12204 (C:=C) j ((2:K)/3)
    (by norm_num [map_div₀,norm_div,map_ofNat,Complex.norm_ofNat]) (by norm_num [map_div₀,norm_div,map_ofNat,Complex.norm_ofNat]) f hf
  exact H.comp (fun z : Sites × Exponents => ⟨z.1,z.2,⟨1,by decide⟩,0⟩)
    (by rintro ⟨a,b⟩ ⟨c,d⟩ h;simpa using h)
end II177
namespace II178
open Polynomial II106 II175 II177 A152
local instance : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
variable {K L C : Type} [Field K] [CharZero K] [NormedField L] [Field C] [IsAlgClosed C] [CharP C 3]
    [NormedAlgebra ℚ_[3] L] [Algebra (ZMod 3) C] [Algebra.IsAlgebraic (ZMod 3) C]
    [Algebra.IsAlgebraic ℚ K] [IsAlgClosed K] [IsAlgClosure ℚ_[3] L] [Algebra K ℂ]
include C in
theorem independent204
    (j : K →+* L) (α : K)


    (ha : 0 < ‖algebraMap K ℂ α‖) (hz : ‖algebraMap K ℂ α‖ < 1)
    (f : PowerSeries K) (hf : Eqn f) :
    AlgebraicIndependent K (fun z : Label 2 (fun _ : Unit => Unit) =>
      value α f z.2.2.1.val z.2.2.2) := by
  refine project204 (C:=C) coupled (node K) j α (by decide) (by decide) (easy C)
    ha hz (allowed j) (fun _ => rfl) ?_
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => f) ?_
  · intro i n hn
    rw [long,eval_add,eval_one,eval_X]
    intro e
    have hs : α^n = -1 := by linear_combination e
    have h := pow_lt_one₀ (norm_nonneg _) hz hn.ne'
    rw [← norm_pow,← map_pow,hs,map_neg,map_one,norm_neg,norm_one] at h
    exact lt_irrefl _ h
  · intro i g
    rw [short,long]
    exact hf
end II178
namespace II178
open Polynomial II106 II175 II177 A152
local instance : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
variable {K L C : Type} [Field K] [CharZero K] [NormedField L] [Field C] [IsAlgClosed C] [CharP C 3]
    [NormedAlgebra ℚ_[3] L] [Algebra (ZMod 3) C] [Algebra.IsAlgebraic (ZMod 3) C]
    [Algebra.IsAlgebraic ℚ K] [IsAlgClosed K] [IsAlgClosure ℚ_[3] L] [Algebra K ℂ]
include C in
theorem coordinates204
    (j : K →+* L) (α : K)


    (ha : 0 < ‖algebraMap K ℂ α‖) (hz : ‖algebraMap K ℂ α‖ < 1)
    (f : PowerSeries K) (hf : Eqn f) :
    AlgebraicIndependent K ![V f (α^4),V f (α^12),V f (α^36)] := by
  have H := (independent204 (C:=C) j (α^4)
    (by rw [map_pow,norm_pow]; exact pow_pos ha _)
    (by rw [map_pow,norm_pow];exact pow_lt_one₀ (norm_nonneg _) hz (by decide)) f hf).comp tags tagsInj
  convert H using 1
  funext i
  fin_cases i <;> simp [tags,V,value,← pow_mul,← mul_assoc]
end II178
namespace II178
open Polynomial II106 II175 II177 A152
local instance : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
variable {K L C : Type} [Field K] [CharZero K] [NormedField L] [Field C] [IsAlgClosed C] [CharP C 3]
    [NormedAlgebra ℚ_[3] L] [Algebra (ZMod 3) C] [Algebra.IsAlgebraic (ZMod 3) C]
    [Algebra.IsAlgebraic ℚ K] [IsAlgClosed K] [IsAlgClosure ℚ_[3] L] [Algebra K ℂ]
open scoped Classical
include C in
theorem worked204
    (j : K →+* L) (α : K)


    (ha : 0 < ‖algebraMap K ℂ α‖) (hz : ‖algebraMap K ℂ α‖ < 1)
    (f : PowerSeries K) (hf : Eqn f) :
    degree f α = if middle α = 0 then 2 else 3 :=
  rankThree _ _ _ _ (first α) (middle α) (last α) (rest α)
    (coordinates204 (C:=C) j α ha hz f hf) (two f hf α hz)
include C in
theorem numbers204
    (j : K →+* L)


    (f : PowerSeries K) (hf : Eqn f) :
    degree f (2/3) = 3 ∧ degree f (-1/2) = 2 := by
  constructor
  · rw [worked204 (C:=C) j _ ?_ ?_ f hf] <;> norm_num [map_ofNat,norm_div,Complex.norm_ofNat,middle,a,b]
  · rw [worked204 (C:=C) j _ ?_ ?_ f hf] <;> norm_num [map_ofNat,norm_div,Complex.norm_ofNat,middle,a,b]
include C in
theorem printedIdeal204
    (j : K →+* L)


    (f : PowerSeries K) (hf : Eqn f) :
    let z : K := -1/2
    RingHom.ker (MvPolynomial.aeval (R:=K) ![V f z,V f (z^4),V f (z^36)]) =
      Ideal.span {MvPolynomial.X 0 - (MvPolynomial.C (-4625/9954 : K) +
        MvPolynomial.C (-4455/6241 : K) * MvPolynomial.X 1 +
        MvPolynomial.C (65/128 : K) * MvPolynomial.X 2)} := by
  let z : K := -1/2
  have ha : 0 < ‖algebraMap K ℂ z‖ := by norm_num [z,map_ofNat,norm_div,Complex.norm_ofNat]
  have hz : ‖algebraMap K ℂ z‖ < 1 := by norm_num [z,map_ofNat,norm_div,Complex.norm_ofNat]
  apply ideal _ _ _ _ _ _ _ (coordinates204 (C:=C) j z ha hz f hf)
  have e := two f hf z hz
  rw [show rest z = -4625/9954 by norm_num [rest,z,a,b],
    show first z = -4455/6241 by norm_num [first,z,a],
    show last z = 65/128 by norm_num [last,z,b],
    show middle z = 0 by norm_num [middle,z,a,b],map_zero,zero_mul,add_zero] at e
  exact e
end II178
namespace II178
open II106 II175 II177 Polynomial A152
local instance : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
variable {K L C : Type} [Field K] [CharZero K] [NormedField L] [Field C] [IsAlgClosed C] [CharP C 3]
    [NormedAlgebra ℚ_[3] L] [Algebra (ZMod 3) C] [Algebra.IsAlgebraic (ZMod 3) C]
    [Algebra.IsAlgebraic ℚ K] [IsAlgClosed K] [IsAlgClosure ℚ_[3] L] [Algebra K ℂ]
include C in
theorem endpoint204
    (j : K →+* L)


    (f : PowerSeries K) (hf : scalar 2 3 1 (by decide) ((1-X)*(1-3*X)) (1-27*X) f) :
    Transcendental K (value ((1:K)/3) f 6 0) := by
  have H := project204 (C:=C) data13 (1,0) j (((1:K)/3)^6) (by decide) (by decide) (easy13 C)
    (by norm_num [map_div₀,norm_div,norm_pow,map_ofNat,Complex.norm_ofNat])
    (by norm_num [map_div₀,norm_div,norm_pow,map_ofNat,Complex.norm_ofNat])
    (by simp) (fun _ => rfl) (by
      intro i n hn
      rw [B13,eval_sub,eval_one,eval_mul,eval_ofNat,eval_X]
      intro e
      have he := congrArg (fun x => ‖algebraMap K ℂ x‖) (sub_eq_zero.mp e)
      norm_num [map_div₀,norm_div,norm_mul,norm_pow,map_ofNat,Complex.norm_ofNat] at he
      have le := pow_le_pow_of_le_one (show (0:ℝ) ≤ 1/729 by norm_num) (by norm_num) hn
      norm_num at le
      linarith)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => f)
    (by intro i g;rw [A13,B13];exact hf)
  simpa [value,pow_mul] using H.transcendental ⟨(),(),⟨1,by decide⟩,0⟩
include C in
theorem collision204
    (j : K →+* L)


    (f : PowerSeries K) (hf : scalar 2 3 1 (by decide) ((1-X)*(1-3*X)) (1-27*X) f) :
    Algebra.trdeg K (IntermediateField.adjoin K (Set.range
      ![value ((1:K)/3) f 1 0,value ((1:K)/3) f 3 0])) = 1 := by
  obtain ⟨e,d⟩ := identities f hf
  exact rankTwo _ _ _ (-8:K) (208/243) (1/2) (1/26) (endpoint204 (C:=C) j f hf) e d (by norm_num)
end II178
namespace II183
open II106 II107 II108 Filter A152
variable {K Ω : Type} [Field K] [CharZero K] [NormedField Ω] [Algebra K Ω] {l q : ℕ} [Fact l.Prime]
    {I : Type} {G : I → Type}
    {L C : Type} [NormedField L] [Field C] [IsAlgClosed C] [CharP C l]
    [Algebra (ZMod l) C]
variable [NormedAlgebra ℚ_[l] L] [IsAlgClosure ℚ_[l] L]
    [Algebra.IsAlgebraic (ZMod l) C] [IsAlgClosed K] [Algebra.IsAlgebraic ℚ K]
    [CompleteSpace Ω] {p : ℕ} [Fact p.Prime] [NormedAlgebra ℚ_[p] Ω] [IsUltrametricDist Ω]
include p in
theorem terminalFinite204 (t : Data l q I G) (N : I → Set (K × K))
    (j : K →+* L) (α : K)

    (hq : 2 ≤ q) (cop : Nat.Coprime q l) (test : tests C t)
    (ha : 0 < ‖algebraMap K Ω α‖) (hz : ‖algebraMap K Ω α‖ < 1)
    (perm : ∀ i, ∀ x ∈ N i, ‖j x.1‖ = 1 ∧ ‖j x.2‖ < 1)
    (F : ∀ b : Block N, G b.1 → Germ K)
    (sol : ∀ b g, solves t b.1 b.2.val g (F b g))
    (m : ℕ) (z : Fin m → Index q G N) :
    ∀ᶠ H : ℕ in atTop, AlgebraicIndependent K
      (fun u : {u : Index q G N // ∃ i, u.val.1 = (z i).val.1} => II181.valAt N Ω α F H u.val) := by
  obtain ⟨w⟩ := II155.setup C hq
  have ct := II204.cor204 t j N F hq cop test w perm sol
  apply eventualGood t N j α hq test ha hz perm (II181.valAt N Ω α F) m z
  intro H
  exact II181.bridge (fun k (u : Good t N α H) => II181.valAt N Ω α F k u.val) H q hq
    (fun E _ _ => II180.criterion (r:=p))
    (II181.build (p:=p) F (activeOfTests t j test perm) hq cop ha hz sol ct H)
theorem terminalInfinite204 [Algebra K ℂ] (t : Data l q I G) (N : I → Set (K × K))
    (j : K →+* L) (α : K)

    (hq : 2 ≤ q) (cop : Nat.Coprime q l) (test : tests C t)
    (ha : 0 < ‖algebraMap K ℂ α‖) (hz : ‖algebraMap K ℂ α‖ < 1)
    (perm : ∀ i, ∀ x ∈ N i, ‖j x.1‖ = 1 ∧ ‖j x.2‖ < 1)
    (F : ∀ b : Block N, G b.1 → Germ K)
    (sol : ∀ b g, solves t b.1 b.2.val g (F b g))
    (m : ℕ) (z : Fin m → Index q G N) :
    ∀ᶠ H : ℕ in atTop, AlgebraicIndependent K
      (fun u : {u : Index q G N // ∃ i, u.val.1 = (z i).val.1} => II181.valAt N ℂ α F H u.val) := by
  obtain ⟨w⟩ := II155.setup C hq
  have ct := II204.cor204 t j N F hq cop test w perm sol
  apply eventualGood t N j α hq test ha hz perm (II181.valAt N ℂ α F) m z
  intro H
  exact II106.bridge (fun k (u : Good t N α H) => II181.valAt N ℂ α F k u.val) H q hq
    (fun E _ _ => II117.arithmetic q)
    (II108.buildPrinted F (activeOfTests t j test perm) hq cop ha hz sol II109.height ct H)
end II183
namespace II183
open II106 II107 II108 Filter A152
variable {K Ω : Type} [Field K] [CharZero K] [NormedField Ω] [Algebra K Ω] {l q : ℕ} [Fact l.Prime]
    {I : Type} {G : I → Type}
    {L C : Type} [NormedField L] [Field C] [IsAlgClosed C] [CharP C l]
    [Algebra (ZMod l) C]
variable [NormedAlgebra ℚ_[l] L] [IsAlgClosure ℚ_[l] L]
    [Algebra.IsAlgebraic (ZMod l) C] [IsAlgClosed K] [Algebra.IsAlgebraic ℚ K]
    [CompleteSpace Ω] {p : ℕ} [Fact p.Prime] [NormedAlgebra ℚ_[p] Ω] [IsUltrametricDist Ω]
include p in
theorem finiteLift204 (t : Data l q I G) (N : I → Set (K × K))
    (j : K →+* L) (α : K)

    (hq : 2 ≤ q) (cop : Nat.Coprime q l) (test : tests C t)
    (ha : 0 < ‖algebraMap K Ω α‖) (hz : ‖algebraMap K Ω α‖ < 1)
    (perm : ∀ i, ∀ x ∈ N i, ‖j x.1‖ = 1 ∧ ‖j x.2‖ < 1)
    (F : ∀ b : Block N, G b.1 → Germ K)
    (sol : ∀ b g, solves t b.1 b.2.val g (F b g))
    (m : ℕ) (z : Fin m → Index q G N) (level : Fin m → ℕ) :
    Lifting t N α F z level Ω hq :=
  lifting t N α F z level hq cop hz sol
    (terminalFinite204 (C:=C) (p:=p) t N j α hq cop test ha hz perm F sol m z)
theorem cor51204 [Algebra K ℂ] (t : Data l q I G) (N : I → Set (K × K))
    (j : K →+* L) (α : K)

    (hq : 2 ≤ q) (cop : Nat.Coprime q l) (test : tests C t)
    (ha : 0 < ‖algebraMap K ℂ α‖) (hz : ‖algebraMap K ℂ α‖ < 1)
    (perm : ∀ i, ∀ x ∈ N i, ‖j x.1‖ = 1 ∧ ‖j x.2‖ < 1)
    (F : ∀ b : Block N, G b.1 → Germ K)
    (sol : ∀ b g, solves t b.1 b.2.val g (F b g))
    (m : ℕ) (z : Fin m → Index q G N) (level : Fin m → ℕ) :
    Lifting t N α F z level ℂ hq :=
  lifting t N α F z level hq cop hz sol
    (terminalInfinite204 (C:=C) t N j α hq cop test ha hz perm F sol m z)
end II183
namespace II185
open II105 II106 II108 PowerSeries A152
variable {K L : Type} [Field K] [CharZero K] [NormedField L]
    {l q : ℕ} [hp : Fact l.Prime] [NormedAlgebra ℚ_[l] L]
    {I : Type} {G : I → Type} {C : Type} [Field C] [IsAlgClosed C]
    [CharP C l] [Algebra (ZMod l) C] [Algebra.IsAlgebraic (ZMod l) C]
    [Algebra.IsAlgebraic ℚ K] [IsAlgClosed K] [IsAlgClosure ℚ_[l] L] [Algebra K ℂ]
theorem cor52204 (t : Data l q I G) (j : K →+* L) (N : I → Set (K × K))
    (F : ∀ b : Block N, G b.1 → Germ K) (hq : 2 ≤ q) (c : Nat.Coprime q l)
    (test : II106.tests C t)
    (nodes : ∀ i, ∀ x ∈ N i, ‖j x.1‖ = 1 ∧ ‖j x.2‖ < 1)
    (sol : ∀ b g, solves t b.1 b.2.val g (F b g))

 :
    AlgebraicIndependent base (fun z : Index q G N =>
      inc (PowerSeries.map (algebraMap K ℂ) (series F z))) := by
  obtain ⟨w⟩ := II155.setup C hq
  have ct := II204.cor204 t j N F hq c test w nodes sol
  cases isEmpty_or_nonempty (Index q G N) with
  | inl he => exact algebraicIndependent_empty_type
  | inr ne =>
    apply rationalAI (fun z : Index q G N => PowerSeries.map (algebraMap K ℂ) (series F z))
    convert extendAI _ (joint N F ct ne.some) using 1
    funext a
    cases a <;> simp
end II185
namespace II184
open II106 II108 II183 PowerSeries
open scoped Classical
variable {K Ω : Type} [Field K] [CharZero K] [NormedField Ω] [Algebra K Ω] {l q : ℕ} [Fact l.Prime]
    {I : Type} {G : I → Type} (t : Data l q I G) (N : I → Set (K × K))
    (α : K) (F : ∀ b : Block N, G b.1 → Germ K)
    {m : ℕ} (z : Fin m → Index q G N) (level : Fin m → ℕ)
end II184
namespace II184
open II183
open II106 II107 II108 Filter A152
variable {K Ω : Type} [Field K] [CharZero K] [NormedField Ω] [Algebra K Ω] {l q : ℕ} [Fact l.Prime]
    {I : Type} {G : I → Type}
    {L C : Type} [NormedField L] [Field C] [IsAlgClosed C] [CharP C l]
    [Algebra (ZMod l) C]
variable [NormedAlgebra ℚ_[l] L] [IsAlgClosure ℚ_[l] L]
    [Algebra.IsAlgebraic (ZMod l) C] [IsAlgClosed K] [Algebra.IsAlgebraic ℚ K]
    [CompleteSpace Ω] {p : ℕ} [Fact p.Prime] [NormedAlgebra ℚ_[p] Ω] [IsUltrametricDist Ω]
theorem scalarCase204 [Algebra K ℂ] (t : Data l q I G) (N : I → Set (K × K))
    (j : K →+* L) (α : K)

    (hq : 2 ≤ q) (cop : Nat.Coprime q l) (test : tests C t)
    (ha : 0 < ‖algebraMap K ℂ α‖) (hz : ‖algebraMap K ℂ α‖ < 1)
    (perm : ∀ i, ∀ x ∈ N i, ‖j x.1‖ = 1 ∧ ‖j x.2‖ < 1)
    (F : ∀ b : Block N, G b.1 → Germ K)
    (sol : ∀ b g, solves t b.1 b.2.val g (F b g))
    (m : ℕ) (z : Fin m → Index q G N) (level : Fin m → ℕ)
    (sc : ∀ i, Scalar N (z i)) :
    (∃ D : Finset ℕ, (∀ d ∈ D, 2 ≤ d) ∧ ∀ i, InClass D (formal N F hq (level i) (z i))) ∧
    LiftAt α ℂ (fun i => formal N F hq (level i) (z i)) :=
  ⟨covered t N F z level hq sc sol,scalarLift t N α F z level hq sc
    (cor51204 (C:=C) t N j α hq cop test ha hz perm F sol m z level)⟩
end II184
