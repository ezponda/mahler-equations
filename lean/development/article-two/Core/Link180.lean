import Core.Main117
noncomputable section
namespace II180
variable {V : Type} [NormedField V] [CompleteSpace V]
def sumValue {E : Type} [Field E] (σ : E →+* V) (z : V) (F : PowerSeries E) : V :=
  ∑' n : ℕ, σ (PowerSeries.coeff n F) * z^n
section
open PowerSeries
variable {K : Type} [Field K] [Algebra K V]
def term (z : V) (f : PowerSeries K) (n : ℕ) := algebraMap K V (coeff n f) * z^n
def conv (z : V) (f : PowerSeries K) := Summable (fun n => ‖term z f n‖)
def ev (z : V) (f : PowerSeries K) := ∑' n, term z f n
variable {f g : PowerSeries K} {z : V}
omit [CompleteSpace V] in
theorem convolution (z : V) (f g : PowerSeries K) (n : ℕ) :
    term z (f*g) n = ∑ m ∈ Finset.antidiagonal n, term z f m.1 * term z g m.2 := by
  simp only [term,coeff_mul,map_sum,Finset.sum_mul]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [map_mul,← Finset.mem_antidiagonal.mp hm,pow_add]
  ring
omit [CompleteSpace V] in
theorem conv.mul (hf : conv z f) (hg : conv z g) : conv z (f*g) := by
  unfold conv
  simp_rw [convolution]
  exact summable_norm_sum_mul_antidiagonal_of_summable_norm hf hg
theorem ev_mul (hf : conv z f) (hg : conv z g) : ev z (f*g) = ev z f * ev z g := by
  unfold ev
  simp_rw [convolution]
  exact (tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hf hg).symm
def atVal (z : V) (f : PowerSeries K) (a : V) := conv z f ∧ ev z f = a
variable {z a b : V} {f g : PowerSeries K}
theorem atVal.add (h : atVal z f a) (k : atVal z g b) : atVal z (f+g) (a+b) := by
  have e : term z (f+g) = fun n => term z f n + term z g n := by funext; simp [term,add_mul]
  constructor
  · rw [conv,e]
    exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun _ => norm_add_le _ _) (h.1.add k.1)
  · rw [ev,e,h.1.of_norm.tsum_add k.1.of_norm,← h.2,← k.2]; rfl
theorem atVal.mul (h : atVal z f a) (k : atVal z g b) : atVal z (f*g) (a*b) :=
  ⟨h.1.mul k.1,by rw [ev_mul h.1 k.1,h.2,k.2]⟩
omit [CompleteSpace V] in
theorem valC (z : V) (a : K) : atVal z (C a) (algebraMap K V a) := by
  have eq : term z (C a) = fun n => if n = 0 then algebraMap K V a else 0 := by
    funext n
    by_cases h : n = 0 <;> simp [term,coeff_C,h]
  simp [atVal,conv,ev,eq,apply_ite]
  apply summable_of_ne_finset_zero (s := {0})
  simp; tauto
omit [CompleteSpace V] in
theorem valX (z : V) : atVal z (X : PowerSeries K) z := by
  have eq : term z (X : PowerSeries K) = fun n => if n = 1 then z else 0 := by
    funext n
    by_cases h : n = 1 <;> simp [term,coeff_X,h]
  simp [atVal,conv,ev,eq,apply_ite]
  apply summable_of_ne_finset_zero (s := {1})
  simp; tauto
end
open MvPolynomial II105 II111
open scoped NumberField Classical
variable {E I : Type} [Field E]
section
variable [Algebra E V]
theorem evalSeries (b : E) (Z : I → PowerSeries E) (v : I → V)
    (h : ∀ i, atVal (algebraMap E V b) (Z i) (v i)) (Q : MvPolynomial (Option I) E) :
    atVal (algebraMap E V b) (germ Z Q)
      (eval₂Hom (algebraMap E V) v (specialize b Q)) := by
  have x : atVal (algebraMap E V b) (PowerSeries.X : PowerSeries E) (algebraMap E V b) := by
    exact valX _
  unfold germ specialize
  induction Q using MvPolynomial.induction_on with
  | C a =>
    rw [aeval_C,aeval_C,MvPolynomial.algebraMap_eq,eval₂Hom_C]
    exact valC _ _
  | add p q hp hq => rw [map_add,map_add,map_add]; exact hp.add hq
  | mul_X p i hp =>
    rw [map_mul,map_mul,map_mul,aeval_X,aeval_X]
    apply hp.mul
    cases i with
    | none => simpa using x
    | some i => simpa using h i
theorem valPow {x y : V} {F : PowerSeries E} (h : atVal x F y) (d : ℕ) :
    atVal x (F^d) (y^d) := by
  induction d with
  | zero => simpa using valC x (1:E)
  | succ d ih => rw [pow_succ,pow_succ];exact ih.mul h
end

theorem vanishes [NumberField E] (σ : E →+* V) (α : E) (G d : ℕ) (Z : I → PowerSeries E)
    (F : PowerSeries E) (Q : MvPolynomial (Option I) E) (W : MvPolynomial I (𝓞 E))
    (hf : Summable (fun n => ‖σ (PowerSeries.coeff n F) * (σ α ^ G)^n‖))
    (hz : ∀ i, Summable (fun n => ‖σ (PowerSeries.coeff n (Z i)) * (σ α ^ G)^n‖))
    (hw : eval₂ (σ.comp (algebraMap (𝓞 E) E)) (fun i => sumValue σ (σ α ^ G) (Z i)) W = 0)
    (div : MvPolynomial.map (algebraMap (𝓞 E) E) W ∣ specialize (α^G) Q) :
    sumValue σ (σ α ^ G) (F^d * germ Z Q) = 0 := by
  let : Algebra E V := σ.toAlgebra
  let v := fun i => sumValue σ (σ α ^ G) (Z i)
  have f : atVal (σ α ^ G) F (sumValue σ (σ α ^ G) F) := ⟨hf,rfl⟩
  have z (i : I) : atVal (algebraMap E V (α^G)) (Z i) (v i) := by
    rw [map_pow];exact ⟨hz i,rfl⟩
  have a := evalSeries (α^G) Z v z Q
  rw [map_pow] at a
  obtain ⟨R,e⟩ := div
  rw [e,map_mul] at a
  have zero : eval₂Hom (algebraMap E V) v (MvPolynomial.map (algebraMap (𝓞 E) E) W) = 0 := by
    change eval₂ σ v _ = 0
    rw [eval₂_map];exact hw
  rw [zero,zero_mul] at a
  exact ((valPow f d).mul a).2.trans (mul_zero _)
end II180
