import ArticleOne.I4ContactoHouse
import Exact.Common
open ArticleI Finset Polynomial
open scoped Classical
namespace I4Contacto
noncomputable section
variable {F : Type*} [NormedField F] {S : Alphabet} {f : Series} {α : K}
variable (φ : K →+* F)

lemma alphabetCount (hs : PrimeSet S) {H M : ℕ} (hi : H ≤ 4^M)
    (T : Finset (Expn S)) (lt : ∀ i ∈ T, index S i < H) :
    T.card ≤ (2*M)^Fintype.card S := by
  have bound (b : ↥T) (j : S) : b.val j < 2*M := by
    have low : 2^(b.val j) ≤ index S b.val := by
      rw [(offAxis hs j b.val).1]
      exact (Nat.pow_le_pow_left (hs _ j.property).two_le _).trans
        (Nat.le_mul_of_pos_right _ (indexPos hs _))
    have l := (lt b.val b.property).trans_le hi
    rw [show 4^M=2^(2*M) by rw [pow_mul];rfl] at l
    exact lt_of_not_ge fun h => l.not_ge ((Nat.pow_le_pow_right (by decide : 0 < 2) h).trans low)
  let a := fun (b : ↥T) (j : S) => (⟨b.val j,bound b j⟩ : Fin (2*M))
  have inj : Function.Injective a := fun i j h =>
    Subtype.ext (Finsupp.ext (fun k => congrArg Fin.val (congrFun h k)))
  simpa [Fintype.card_fun] using Fintype.card_le_of_injective a inj

-- Adapted from Exact.Fraction and Exact.PrefixCost.
theorem placeDilations (lt : ‖φ α‖ < 1) (hf : AllowedRHS f) :
    ∃ (s : Constants) (k : ℕ), ∀ d : ℕ, 0 < d → FractionBound s α (k*d) (V d f) := by
  obtain ⟨_,N,D,h,cy⟩ := hf
  obtain ⟨s,k,u⟩ := polynomialCost α N
  obtain ⟨v,l,w⟩ := polynomialCost α D
  refine ⟨s ∪ v,N.natDegree+D.natDegree+k+l,fun d hd =>
    ⟨_,_,composeRep h hd,?_,?_,?_,?_,?_⟩⟩
  · rw [eval_comp,eval_pow,eval_X]
    intro e
    have z : D.eval₂ embed (embed (α^d)) = 0 := by rw [← eval_map,eval_map_apply,e,map_zero]
    obtain ⟨m,hm,r⟩ := cy _ z
    have t : (α^d)^m = 1 := embed.injective (by rw [map_pow,r,map_one])
    have a : ‖φ α‖^(d*m) = 1 := by rw [pow_mul,← norm_pow,← norm_pow,← map_pow,← map_pow,t,map_one,norm_one]
    exact (pow_lt_one₀ (norm_nonneg _) lt (Nat.mul_pos hd hm).ne').ne a
  · rw [natDegree_comp,natDegree_X_pow];exact Nat.mul_le_mul_right _ (by omega)
  · rw [natDegree_comp,natDegree_X_pow];exact Nat.mul_le_mul_right _ (by omega)
  · rw [eval_comp,eval_pow,eval_X]
    exact .raise (weightExtend Finset.subset_union_left (u d hd)) (Nat.mul_le_mul_right _ (by omega))
  · rw [eval_comp,eval_pow,eval_X]
    exact .raise (weightExtend Finset.subset_union_right (w d hd)) (Nat.mul_le_mul_right _ (by omega))

theorem alphabetPrefix (hs : PrimeSet S) (a : PrefixData S f) (lt : ‖φ α‖ < 1) :
    ∃ (s : Constants) (C : ℕ), ∀ M H : ℕ, 0 < M → H ≤ 4^M →
      ∃ n : ℕ, n*M^2 ≤ C*H ∧ FractionBound s α n (prefixAt hs a H (M^(Fintype.card S+2))) := by
  obtain ⟨s,k,u⟩ := growthInverse hs a
  obtain ⟨v,l,g⟩ := placeDilations φ lt a.rhs
  refine ⟨s ∪ v,2^Fintype.card S*(k+l+1),?_⟩
  intro M H hm hi
  let P := inversePrefix hs H (M^(Fintype.card S+2)) a.U
  let T := P.support
  have mw := pow_pos hm (Fintype.card S+2)
  have cut := prefixIndex hs a H _ mw
  have size := alphabetCount hs hi T (fun i h =>
    lt_of_le_of_lt (Nat.le_mul_of_pos_right _ mw) (cut i h))
  by_cases empty : T = ∅
  · have eq : P = 0 := MvPolynomial.support_eq_empty.mp empty
    refine ⟨0,by simp,?_⟩
    change FractionBound _ _ _ (applyOp _ P _)
    rw [eq,opZero]
    exact fractionZero
  obtain ⟨j,hj⟩ := nonempty_iff_ne_empty.mpr empty
  let A := H/M^(Fintype.card S+2)
  have small (i) (h : i ∈ T) : index S i ≤ A :=
    (Nat.le_div_iff_mul_le mw).mpr (cut i h).le
  have one : 1 ≤ A := (indexPos hs j).trans_le (small j hj)
  refine ⟨T.card*((k+l)*A+1),?_,?_⟩
  · calc
      _ ≤ ((2*M)^Fintype.card S*((k+l)*A+A))*M^2 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul size (Nat.add_le_add_left one _))
      _ = 2^Fintype.card S*(k+l+1)*(A*M^(Fintype.card S+2)) := by rw [mul_pow,pow_add]; ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.div_mul_le_self H (M^(Fintype.card S+2)))
  · apply fractionFinset
    intro i h
    have low := small i h
    have price := u (index S i) i (Nat.lt_two_pow_self)
    have co : P.coeff i = MvPowerSeries.coeff i a.U := by
      rw [show P = _ from rfl,prefixCoefficient hs H mw,ite_eq_left (cut i h)]
    rw [co,Nat.add_mul]
    exact fractionSmul (Weight.raise (weightExtend subset_union_left price)
      (Nat.mul_le_mul_left _ low))
      (fractionRaise (g _ (indexPos hs i)) subset_union_right (Nat.mul_le_mul_left _ low))

variable {I : Type} [Fintype I]

def sectionCut (hs : PrimeSet S) {g : I → Series} (a : ∀ i, PrefixData S (g i)) (H M : ℕ) :=
  fun i => prefixAt hs (a i) H (M^(Fintype.card S+2))

theorem commonAtPlace {g : I → Series} (hs : PrimeSet S) (a : ∀ i, PrefixData S (g i))
    (lt : ‖φ α‖ < 1) :
    ∃ (s : Constants) (C : ℕ), ∀ M H : ℕ, 0 < M → H ≤ 4^M →
      ∃ m : ℕ, m*M^2 ≤ C*H ∧ Nonempty (CommonFraction s α m (sectionCut hs a H M)) := by
  choose u k b using fun i => alphabetPrefix φ hs (a i) lt
  refine ⟨univ.biUnion u,∑ i, k i,?_⟩
  intro M H hm hi
  choose n e g' using fun i => b i M H hm hi
  refine ⟨∑ i, n i,?_,combineFractions n fun i =>
    fractionRaise (g' i) (subset_biUnion_of_mem u (mem_univ i)) le_rfl⟩
  rw [Finset.sum_mul,Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => e i

theorem orderAtCut {g : I → Series} (hs : PrimeSet S) (a : ∀ i, PrefixData S (g i))
    (lt : ‖φ α‖ < 1) (sol : ∀ i, SolutionOn S (g i))
    (li : LinearIndependent K (cl ∘ g)) (d : ℕ) :
    ∃ J₀ M₀, ∀ J ≥ J₀, ∀ M ≥ M₀, ∀ H : ℕ, M^2 < H → H ≤ 4^M →
      ∀ {E : List ℤ}, (∀ x ∈ E, 0 ≤ x ∧ x ≤ H) →
      ∀ {L m : ℕ} {P : Form I}, P ≠ 0 → Offer E L m d P →
      let U := MvPolynomial.aeval (formalInputs g (sectionCut hs a H M)) P
      ∃ w, w+M^2 < J*H ∧ (∀ j < w, PowerSeries.coeff j U = 0) ∧ PowerSeries.coeff w U ≠ 0 := by
  obtain ⟨s,C,bd⟩ := commonAtPlace φ hs a lt
  obtain ⟨J₀,ord⟩ := actualorder hs g sol li d
  refine ⟨J₀,C*d+1,?_⟩
  intro J hj M hm H l u E ran L m P nz off
  obtain ⟨n,h,⟨r⟩⟩ := bd M H (by omega) u
  have room : n*d ≤ H := by
    apply Nat.le_of_mul_le_mul_right _ (pow_pos (show 0 < M by omega) 2)
    have t : C*d ≤ M^2 := by nlinarith
    calc
      _ = n*M^2*d := by ring
      _ ≤ C*H*d := Nat.mul_le_mul_right _ h
      _ = H*(C*d) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ t
  exact ord J hj l ⟨r.D,r.N,n,r.zero,r.degree,r.numerators,r.equation,room⟩ ran nz off
