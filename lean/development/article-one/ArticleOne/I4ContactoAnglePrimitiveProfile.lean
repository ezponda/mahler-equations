import ArticleOne.I4ContactoAngleRayCommon
import Mathlib.Algebra.GCDMonoid.Finset
open ArticleI Real Finset
open scoped Classical
namespace I4Contacto.Angles

def PrimitiveRay {S : Alphabet} (a : Expn S) : Prop :=
  univ.gcd (fun p : S => a p) = 1

theorem primitiveOfDirection {S : Alphabet} (hs : PrimeSet S) {a b : Expn S}
    (pa : 1 < index S a) (pb : 1 < index S b)
    (pra : PrimitiveRay a) (prb : PrimitiveRay b)
    (eq : Effective.direction a = Effective.direction b) : a = b := by
  let A := log (index S a)
  let B := log (index S b)
  have pA : 0 < A := log_pos (by exact_mod_cast pa)
  have pB : 0 < B := log_pos (by exact_mod_cast pb)
  have cross (p : S) : (a p:ℝ)*B = (b p:ℝ)*A := by
    have e := congrFun eq p
    have h : (a p:ℝ)*log p.val/A = (b p:ℝ)*log p.val/B := e
    have q := (div_eq_div_iff pA.ne' pB.ne').mp h
    have pp : 0 < log (p.val:ℝ) := log_pos (by exact_mod_cast (hs _ p.property).one_lt)
    apply mul_right_cancel₀ pp.ne'
    linear_combination q
  have cross' (p q : S) : b q*a p = a q*b p := by
    have r : ((b q:ℝ)*a p)*B = ((a q:ℝ)*b p)*B := by
      linear_combination (b q:ℝ)*cross p-(b p:ℝ)*cross q
    exact_mod_cast mul_right_cancel₀ pB.ne' r
  ext q
  have e : (univ.gcd (fun p : S => b q*a p)) = univ.gcd (fun p : S => a q*b p) := by
    congr 1
    funext p
    exact cross' p q
  rw [Finset.gcd_mul_left,Finset.gcd_mul_left,pra,prb,mul_one,mul_one] at e
  simpa using e.symm

theorem primitiveProfiles {S : Alphabet} {ι : Type} [Fintype ι]
    (hs : PrimeSet S) (base : ι → Expn S) (distinct : Function.Injective base)
    (pos : ∀ i, 1 < index S (base i)) (primitive : ∀ i, PrimitiveRay (base i)) :
    Function.Injective (rayProfile base) := by
  have nonzero (i : ι) : Effective.direction (base i) ≠ 0 := by
    intro h
    have r := Effective.logProduct hs (base i)
    have p : 0 < log (index S (base i)) := log_pos (by exact_mod_cast pos i)
    have z (q : S) : (base i q:ℝ)*log q.val = 0 := by
      have q' : (base i q:ℝ)*log q.val/log (index S (base i)) = 0 := congrFun h q
      exact (div_eq_zero_iff.mp q').resolve_right p.ne'
    simp only [z,sum_const_zero] at r
    exact p.ne' r
  intro i j eq
  cases i with
  | none =>
    cases j with
    | none => rfl
    | some j => exact (nonzero j eq.symm).elim
  | some i =>
    cases j with
    | none => exact (nonzero i eq).elim
    | some j => exact congrArg some (distinct
        (primitiveOfDirection hs (pos i) (pos j) (primitive i) (primitive j) eq))

theorem uniformProfileGap {ι σ : Type} [Fintype ι] [Nonempty ι]
    (x : ι → σ → ℝ) (inj : Function.Injective x) :
    ∃ Δ > 0, ∀ i j, i ≠ j → ∃ p, Δ ≤ |x i p-x j p| := by
  have witnesses (i j : ι) (h : i ≠ j) : ∃ p, x i p ≠ x j p := by
    by_contra! h'
    exact h (inj (funext h'))
  choose p hp using witnesses
  let w (ij : ι × ι) :=
    if e : ij.1 = ij.2 then 1 else |x ij.1 (p ij.1 ij.2 e)-x ij.2 (p ij.1 ij.2 e)|
  have wp (ij : ι × ι) : 0 < w ij := by
    unfold w
    split
    · norm_num
    exact abs_pos.mpr (sub_ne_zero.mpr (hp _ _ (by assumption)))
  let T := (univ : Finset (ι × ι)).image w
  have hT : T.Nonempty := univ_nonempty.image _
  refine ⟨T.min' hT,?_,fun i j ne => ⟨p i j ne,?_⟩⟩
  · obtain ⟨ij,_,e⟩ := mem_image.mp (min'_mem T hT)
    exact e ▸ wp ij
  have l := min'_le T (w (i,j)) (mem_image_of_mem w (mem_univ (i,j)))
  simpa only [w,dite_eq_right ne] using l
