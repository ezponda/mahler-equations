import Core.Surj164
import Core.Moore164
import Core.Integral161
import Core.Finite161
noncomputable section
namespace II210
open MvPolynomial
open scoped Classical
variable {K : Type} [Field K] {n l : ℕ} [hp : Fact l.Prime] [CharP K l]
local notation "I" => Fin n
structure Row (K : Type) [Field K] (n l : ℕ) where
  ht : Fin n → ℕ
  a : Fin n → K
  b : Fin n → K
  nz : ∀ i, a i ≠ 0
  R : Fin n → MvPolynomial (Fin n) K
variable (p : Row K n l)
def earlier (i j : I) := p.ht j < p.ht i ∧ (p.b i ≠ 0 → p.b j ≠ 0)
variable {A : Type} [CommRing A] [Algebra K A]
def rest (x : I → A) (i : I) :=
  aeval (fun j => if earlier p i j then x j else 0) (p.R i)
def value (x : I → A) (i : I) :=
  algebraMap K A (p.a i)*x i + algebraMap K A (p.b i)*(x i)^l + rest p x i
def poly (i : I) : MvPolynomial I K := value p X i

theorem finite : (aeval (R:=K) (poly p)).toRingHom.Finite := by
  apply II161.finite
  intro i
  induction i using WellFounded.induction (InvImage.wf p.ht wellFounded_lt) with
  | h i ih =>
    let S := II161.out (poly p)
    have mem : poly p i ∈ S := Algebra.subset_adjoin (Set.mem_range_self i)
    have out : IsIntegral S (poly p i) := isIntegral_algebraMap (x := (⟨_,mem⟩ : S))
    have low : IsIntegral S (rest p X i : MvPolynomial I K) :=
      II161.mask (poly p) (earlier p i) (fun j hj => ih j hj.1) (p.R i)
    have lead := out.sub low
    unfold poly value at lead
    rw [add_sub_cancel_right] at lead
    by_cases h : p.b i = 0
    · rw [h,map_zero,zero_mul,add_zero] at lead
      have c : IsIntegral S (algebraMap K (MvPolynomial I K) (p.a i)⁻¹) :=
        isIntegral_algebraMap (x := algebraMap K S (p.a i)⁻¹)
      have H := c.mul lead
      rwa [← mul_assoc,← map_mul,inv_mul_cancel₀ (p.nz i),map_one,one_mul] at H
    · let M : Matrix Unit Unit K := p.b i • (1 : Matrix Unit Unit K)
      have inv : IsUnit M := by
        rw [show M = algebraMap K (Matrix Unit Unit K) (p.b i) by simp [M,Algebra.algebraMap_eq_smul_one]]
        exact (isUnit_iff_ne_zero.mpr h).map (algebraMap K (Matrix Unit Unit K))
      apply II161.block (l:=l) S M inv (p.a i) (fun _ => X i) _ ()
      intro j
      simpa [M] using lead

omit hp [CharP K l] in
theorem solve (target : I → A)
    (pick : I → A → A)
    (law : ∀ i z, algebraMap K A (p.a i)*pick i z +
        algebraMap K A (p.b i)*(pick i z)^l = z) :
    ∃ x : I → A, value p x = target := by
  let wf := InvImage.wf p.ht (wellFounded_lt : WellFounded ((· < ·) : ℕ → ℕ → Prop))
  let step := fun (i : I) (y : ∀ j, p.ht j < p.ht i → A) =>
    pick i (target i - aeval (fun j => if h : earlier p i j then y j h.1 else 0) (p.R i))
  let x : I → A := wf.fix step
  refine ⟨x,?_⟩
  funext i
  have eq : x i = pick i (target i - rest p x i) := by
    change wf.fix step i = _
    rw [WellFounded.fix_eq]
    simp [step,rest,x]
  unfold value
  rw [eq,law,sub_add_cancel]

theorem onto [IsAlgClosed K] : Function.Surjective (value p (A:=K)) := by
  have h (i : I) (z : K) : ∃ x : K, p.a i*x+p.b i*x^l=z := by
    by_cases b : p.b i = 0
    · exact ⟨z/p.a i,by simp [b,mul_div_cancel₀ z (p.nz i)]⟩
    obtain ⟨S,hs,e⟩ := II164.linearized (l:=l) _ _ (p.nz i) b z
    obtain ⟨x,hx⟩ := Finset.card_pos.mp (hs.symm ▸ hp.out.pos : 0 < S.card)
    exact ⟨x,(e x).mp hx⟩
  choose pick law using h
  exact fun z => solve p z pick law
def splitRow : Row K n l where
  ht := p.ht
  a i := if p.b i = 0 then p.a i else 1
  b _ := 0
  nz i := by split; exact p.nz i; exact one_ne_zero
  R i := if p.b i = 0 then p.R i else 0

omit hp [CharP K l] in
theorem split_value (x : I → A) (i : I) :
    value (splitRow p) x i = if p.b i = 0 then value p x i else x i := by
  by_cases b : p.b i = 0 <;> simp [value,rest,splitRow,earlier,b]

omit hp [CharP K l] in
theorem triInj (h : ∀ i, p.b i = 0) : Function.Injective (value p (A:=A)) := by
  intro x y he
  funext i
  induction i using WellFounded.induction (InvImage.wf p.ht wellFounded_lt) with
  | h i ih =>
    have er : rest p x i = rest p y i := by
      unfold rest
      congr 2
      funext j
      split
      · next hj => exact ih j hj.1
      · rfl
    have e := congrFun he i
    simp only [value,er,h,map_zero,zero_mul,add_zero,add_left_inj] at e
    have m := congrArg (fun z => algebraMap K A (p.a i)⁻¹ * z) e
    simpa only [← mul_assoc,← map_mul,inv_mul_cancel₀ (p.nz i),map_one,one_mul] using m

omit hp [CharP K l] in
theorem natural (x : I → MvPolynomial I K) (z : I → A) (i : I) :
    aeval z (value p x i) = value p (fun j => aeval z (x j)) i := by
  simp only [value,rest,map_add,map_mul,map_pow,AlgHom.commutes]
  congr 1
  rw [← AlgHom.comp_apply]
  congr 1
  ext j
  simp only [AlgHom.comp_apply,aeval_X]
  split <;> simp

omit hp [CharP K l] in
theorem inverse : ∃ U : I → MvPolynomial I K, ∀ (A : Type) [CommRing A] [Algebra K A],
    Function.LeftInverse (fun z i => aeval z (U i)) (value (splitRow p) (A:=A)) ∧
    Function.RightInverse (fun z i => aeval z (U i)) (value (splitRow p) (A:=A)) := by
  let r := splitRow p
  have b : ∀ i, r.b i = 0 := fun _ => rfl
  obtain ⟨U,hu⟩ := solve r (X : I → MvPolynomial I K)
    (fun i z => C (r.a i)⁻¹ * z) (by
      intro i z
      simp only [b,map_zero,zero_mul,add_zero,algebraMap_eq,← mul_assoc,
        ← map_mul,mul_inv_cancel₀ (r.nz i),map_one,one_mul])
  refine ⟨U, fun A _ _ => ?_⟩
  have right (z : I → A) : value r (fun i => aeval z (U i)) = z := by
    funext i
    rw [← natural,hu,aeval_X]
  exact ⟨fun x => triInj r b (right _),right⟩
theorem moore (M U : Matrix I I K) (unit : IsUnit M)
    (tw : ∀ i j, (∑ k, M i k * U k j) = (M i j)^l) (s : ℕ) :
    (iterateFrobenius K l s).mapMatrix M * (iterateFrobenius K l s).mapMatrix U *
      (iterateFrobenius K l (s+1)).mapMatrix M⁻¹ = 1 ∧
    (iterateFrobenius K l s).mapMatrix M * (iterateFrobenius K l s).mapMatrix M⁻¹ = 1 := by
  have inv := Matrix.mul_nonsing_inv M (Matrix.isUnit_iff_isUnit_det M |>.mp unit)
  constructor
  · have eq : (iterateFrobenius K l s).mapMatrix (M*U) =
        (iterateFrobenius K l (s+1)).mapMatrix M := by
      ext i j
      change iterateFrobenius K l s ((M*U) i j) = iterateFrobenius K l (s+1) (M i j)
      rw [Matrix.mul_apply,tw,iterateFrobenius_def,iterateFrobenius_def,← pow_mul,
        pow_succ' l s]
    rw [← map_mul,eq,← map_mul,inv,map_one]
  · rw [← map_mul,inv,map_one]

theorem diagonal (q j s : ℕ) (a b d x y : K) :
    (((q:K)^j*a)^(l^s)*x + (((q:K)*l)^j*b)^(l^s)*x^l +
      ((q:K)^j*d)^(l^s)*y) =
    if j = 0 then a^(l^s)*x + b^(l^s)*x^l + d^(l^s)*y
    else ((q:K)^j*a)^(l^s)*x + ((q:K)^j*d)^(l^s)*y := by
  split
  · next h => simp [h]
  · next h => simp [zero_pow h,zero_pow (pow_ne_zero s hp.out.ne_zero)]
omit hp [CharP K l] in
theorem scalar (x y : I → A) (eq : ∀ i, p.b i ≠ 0 → x i = y i)
    (i : I) (hi : p.b i ≠ 0) : value p x i = value p y i := by
  have restEq : rest p x i = rest p y i := by
    unfold rest
    congr 2
    funext j
    split
    · next hj => exact eq j (hj.2 hi)
    · rfl
  rw [value,value,restEq,eq i hi]
end II210
