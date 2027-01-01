import Core.Skeleton150
import Mathlib.LinearAlgebra.Dual.Lemmas

noncomputable section
namespace II151
open II105 II150 MvPolynomial
open scoped Classical
variable {Ω E : Type} [Field Ω] [Field E]
theorem denseChange {n : ℕ} (f : Ω →+* E) {S : Set (Fin n → Ω)}
    (h : dense S) (P : MvPolynomial (Fin n) E)
    (z : ∀ a ∈ S, eval (f ∘ a) P = 0) : P = 0 := by
  let : Algebra Ω E := f.toAlgebra
  ext i
  simp
  by_contra hi
  obtain ⟨g,hg⟩ := Module.Projective.exists_dual_ne_zero Ω hi
  let Q : MvPolynomial (Fin n) Ω := ∑ d ∈ P.support, monomial d (g (P.coeff d))
  have vanish (a : Fin n → Ω) : eval a Q = g (eval (f ∘ a) P) := by
    conv_rhs => rw [P.as_sum]
    unfold Q
    rw [map_sum,map_sum,map_sum]
    apply Finset.sum_congr rfl
    intro d hd
    rw [eval_monomial,eval_monomial]
    let r := d.prod fun j m => a j ^ m
    have e : (d.prod fun j m => (f ∘ a) j ^ m) = f r := by
      simp only [r,Finsupp.prod,map_prod,map_pow,Function.comp_apply]
    rw [e,mul_comm (P.coeff d),show f r * P.coeff d = r • P.coeff d from (Algebra.smul_def _ _).symm,
      map_smul,smul_eq_mul,mul_comm]
  have zero := h Q (fun a ha => by rw [vanish,z a ha,map_zero])
  have qi : Q.coeff i = g (P.coeff i) := by
    unfold Q
    rw [coeff_sum,Finset.sum_eq_single i]
    · simp
    · intro d _ dn; simp [coeff_monomial,dn]
    · exact fun hn => False.elim (hn (mem_support_iff.mpr hi))
  exact hg (qi.symm.trans (by simp [zero]))
variable {l : ℕ} [hp : Fact l.Prime]
    {K L : Type} [Field K] [CharZero K] [NormedField L] [NormedAlgebra ℚ_[l] L]
    {I : Type} {G : I → Type} {j : K →+* L}
variable {R T : Type} [CommRing R] [CommRing T] (s : Columns l j G)
def coords (F : Fin s.count → WittVector l R) (k : Fin s.dim) : R :=
  (F (s.index k).1).coeff (s.index k).2.val
omit [CharZero K] in
theorem truncCoords (F : Fin s.count → WittVector l R) (i : Fin s.count) :
    WittVector.truncate (s.len i) (vec s (coords s F) i) = WittVector.truncate (s.len i) (F i) := by
  ext n
  rw [WittVector.coeff_truncate,WittVector.coeff_truncate,vec,WittVector.coeff_mk,dite_eq_left n.isLt]
  exact congrArg (fun u : Σ j, Fin (s.len j) => (F u.1).coeff u.2.val) (s.index.apply_symm_apply ⟨i,n⟩)
omit [CharZero K] in
theorem plusOnto (a : Fin s.dim → R) : Function.Surjective (plus s a) := by
  intro b
  refine ⟨coords s (vec s b - vec s a),?_⟩
  funext k
  let i := (s.index k).1
  let n := (s.index k).2
  have eq : WittVector.truncate (s.len i)
      (vec s a i + vec s (coords s (vec s b - vec s a)) i) =
      WittVector.truncate (s.len i) (vec s b i) := by
    rw [map_add,truncCoords,Pi.sub_apply,map_sub,add_sub_cancel]
  have e := congrArg (TruncatedWittVector.coeff n) eq
  rw [WittVector.coeff_truncate,WittVector.coeff_truncate] at e
  apply e.trans
  rw [vec,WittVector.coeff_mk,dite_eq_left n.isLt]
  exact congrArg b (s.index.symm_apply_apply k)

omit [CharZero K] in
theorem vecMap (f : R →+* T) (a : Fin s.dim → R) (i : Fin s.count) :
    WittVector.map f (vec s a i) = vec s (f ∘ a) i := by
  ext n
  by_cases hn : n < s.len i <;> simp [vec,hn]
omit [CharZero K] in
theorem plusMap (f : R →+* T) (a b : Fin s.dim → R) (k : Fin s.dim) :
    f (plus s a b k) = plus s (f ∘ a) (f ∘ b) k := by
  unfold plus
  simp only [← WittVector.map_coeff,map_add,vecMap]

def pullTranslation (f : Ω →+* E) (x : Fin s.dim → E) :=
  eval₂Hom (C.comp f) (plus s (C ∘ x) (X : Fin s.dim → MvPolynomial (Fin s.dim) E))
omit [CharZero K] in
theorem pullTranslationEval (f : Ω →+* E) (x y : Fin s.dim → E)
    (P : MvPolynomial (Fin s.dim) Ω) :
    eval y (pullTranslation s f x P) = eval₂Hom f (plus s x y) P := by
  unfold pullTranslation
  rw [map_eval₂Hom]
  have c : (eval y).comp (C.comp f) = f := by ext a; simp
  have t : eval y ∘ (C ∘ x) = x := by ext a; simp
  have r : eval y ∘ X = y := by ext a; simp
  simp only [c,plusMap,t,r]

variable {A : Type} [Field A] [Algebra (ZMod l) A]
theorem denseLocus (w : World A Ω E) (h : dense (stabilizer s w)) (y : Fin s.dim → E) :
    y ∈ locus s w := by
  intro P van
  have z : pullTranslation s w.inc (point s w) P = 0 := by
    apply denseChange w.inc h
    intro k hk
    rw [pullTranslationEval]
    exact hk (point s w) (fun _ e => e) P van
  obtain ⟨u,rfl⟩ := plusOnto s (point s w) y
  rw [← pullTranslationEval,z,map_zero]

section Specialize
variable {n : ℕ} (w : World A Ω E)
def specialize (P : TestPoly A n) :=
  MvPolynomial.map (Polynomial.eval₂RingHom w.c w.x) (optionEquivRight A (Fin n) P)
omit [Algebra (ZMod l) A] in
theorem injectX : Function.Injective (Polynomial.eval₂RingHom w.c w.x) := by
  intro P Q e
  apply sub_eq_zero.mp
  apply w.transcendental
  change (Polynomial.eval₂RingHom w.c w.x) (P-Q) = 0
  rw [map_sub,e,sub_self]
omit [Algebra (ZMod l) A] in
theorem specializeNZ (P : TestPoly A n) (pn : P ≠ 0) : specialize w P ≠ 0 := by
  intro e
  have E := MvPolynomial.map_injective (σ := Fin n) (f := Polynomial.eval₂RingHom w.c w.x) (injectX w)
  exact pn ((optionEquivRight A (Fin n)).injective
    (E (e.trans (by rw [map_zero,map_zero]))))
omit [Algebra (ZMod l) A] in
theorem infiniteE (w : World A Ω E) : Infinite E := by
  have f : Function.Injective (fun i : ℕ => w.inc ((Polynomial.eval₂RingHom w.c w.x)
      ((Polynomial.X : Polynomial A)^i))) := by
    intro i j e
    have d := congrArg Polynomial.natDegree (injectX w (w.inc.injective e))
    simpa using d
  exact Infinite.of_injective _ f
omit [Algebra (ZMod l) A] in
theorem specializeEval (Z : Fin n → PowerSeries A) (P : TestPoly A n) :
    eval₂Hom w.inc (w.ps ∘ Z) (specialize w P) = w.ps (germ Z P) := by
  unfold specialize germ
  induction P using induction_on with
  | C a =>
    rw [optionEquivRight_C,map_C,eval₂Hom_C,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_C,
      aeval_C]
    exact (w.atC a).symm
  | add P Q a b => rw [map_add,map_add,map_add,a,b,map_add,map_add]
  | mul_X P i a =>
    rw [map_mul,map_mul,map_mul,a,map_mul,map_mul,aeval_X]
    cases i with
    | none =>
      rw [optionEquivRight_X_none,map_C,eval₂Hom_C,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_X]
      exact congrArg (_ * ·) w.atX.symm
    | some k => rw [optionEquivRight_X_some,map_X,eval₂Hom_X']; rfl
end Specialize

theorem spread (w : World A Ω E) (h : dense (stabilizer s w)) :
    ∀ P : TestPoly A s.dim, P ≠ 0 → germ (reduced A s) P ≠ 0 := by
  intro P pn zero
  have z : eval₂Hom w.inc (point s w) (specialize w P) = 0 := by
    rw [point,specializeEval,zero,map_zero]
  let : Infinite E := infiniteE w
  have eq : MvPolynomial.map w.inc (specialize w P) = 0 := by
    apply MvPolynomial.funext
    intro y
    rw [map_zero,← eval₂_eq_eval_map]
    exact denseLocus s w h y _ z
  exact specializeNZ w P pn (MvPolynomial.map_injective (f := w.inc) w.inc.injective
    (eq.trans (map_zero _).symm))
end II151
