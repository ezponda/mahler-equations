import ArticleOne.I4BaseValuationRank
import Mathlib.NumberTheory.Padics.PadicVal.Basic
noncomputable section
namespace I6B
open ArticleI I4Base I4Base.Valuation MvPolynomial
variable {S : Alphabet} {I : Type} [Fintype I]

structure Bases (S : Alphabet) : Prop where
  gt : ∀ g : S, 1 < g.val
  cop : Pairwise fun g h : S => g.val.Coprime h.val

structure Weight (S : Alphabet) (M b D : ℕ) where
  indexPos : 0 < M
  maskPos : 0 < b
  A : Fin M → (S → Fin b) → MvPolynomial S K
  bound : ∀ r τ, (A r τ).totalDegree ≤ D

def ν (n : ℕ) (g : S) := padicValNat g.val n

def Weight.seq {M b D : ℕ} (a : Weight S M b D) (n : ℕ) : K :=
  if n = 0 then 0 else
    eval (fun g : S => (ν n g : K))
      (a.A ⟨n % M, Nat.mod_lt _ a.indexPos⟩
        (fun g => ⟨ν n g % b, Nat.mod_lt _ a.maskPos⟩))

theorem shift {g u n : ℕ} (hg : 1 < g) (hu : 0 < u) (hn : 0 < n)
    (hc : g.Coprime u) (e : ℕ) :
    padicValNat g (g^e * (u*n)) = e + padicValNat g n := by
  have gp : 0 < g := by omega
  have h := @padicValNat_dvd_iff_le_of_ne_one g hg.ne'
  apply le_antisymm
  · by_contra! bad
    have d := (h (show g^e * (u*n) ≠ 0 by positivity)).mpr
      (show e + (padicValNat g n + 1) ≤ _ by omega)
    rw [pow_add] at d
    have l := (h hn.ne').mp ((hc.pow_left _).dvd_of_dvd_mul_left
      (Nat.dvd_of_mul_dvd_mul_left (by positivity) d))
    omega
  · apply (h (by positivity)).mp
    rw [pow_add]
    exact Nat.mul_dvd_mul_left _ (dvd_mul_of_dvd_right ((h hn.ne').mpr le_rfl) _)

theorem prescribed (hs : PrimeSet S) (size : S.card ≤ 2)
    (P : I → MvPolynomial S K) {x : K} (hx : InDisc x) :
    Specializes (valuationSeries ∘ P) x ∧
    Algebra.trdeg K (IntermediateField.adjoin K (Set.range
      (fun i => valuationValue (P i) (embed x)))) = (weightRank P : Cardinal) ∧
    R1.functionalDegree (valuationSeries ∘ P) = (weightRank P : Cardinal) := by
  have h := (first S hs size x hx I (valuationSeries ∘ P)
    (fun i => valuationSolution hs (P i))).1
  exact ⟨h, (valuationRankOfSpecializes hs P h).2, valuationFunctionalRank hs P⟩

def dil (v : S → ℕ) := ∏ g : S, g.val ^ v g

theorem dil_pos (hs : Bases S) (v : S → ℕ) : 0 < dil v :=
  Finset.prod_pos fun i _ => pow_pos (lt_trans Nat.zero_lt_one (hs.gt i)) _

theorem dil_shift (hs : Bases S) (v : S → ℕ) {n : ℕ} (hn : 0 < n) (g : S) :
    ν (dil v * n) g = v g + ν n g := by
  classical
  unfold ν dil
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ g), mul_assoc]
  apply shift (hs.gt g) _ hn
  · apply Nat.Coprime.prod_right
    intro i hi
    exact (hs.cop (Finset.mem_erase.mp hi).1.symm).pow_right _
  · exact Finset.prod_pos fun i _ => pow_pos (lt_trans Nat.zero_lt_one (hs.gt i)) _

def Periodic (a : ℕ → K) := ∃ T : ℕ, 0 < T ∧ ∀ n m : ℕ, 0 < n → 0 < m →
  n % T = m % T → a n = a m

theorem mask_constant (hs : Bases S) {M b D : ℕ} (a : Weight S M b D)
    (hp : Periodic a.seq) :
    ∃ c : K, ∀ τ, a.A ⟨0,a.indexPos⟩ τ = C c := by
  obtain ⟨L,hL,h⟩ := hp
  let T := M * L
  have hT := Nat.mul_pos a.indexPos hL
  change 0 < T at hT
  refine ⟨a.seq T, fun τ => ?_⟩
  let v (g : S) (j : ℕ) := (τ g).val + (ν T g)*(b-1) + b*j
  let f (g : S) (j : ℕ) : K := ↑(v g j + ν T g)
  apply MvPolynomial.funext_set (fun g => Set.range (f g))
  · intro g
    apply Set.infinite_range_of_injective
    intro i j e
    unfold f at e
    have e' := Nat.cast_injective (R := K) e
    exact Nat.eq_of_mul_eq_mul_left a.maskPos (Nat.add_left_cancel (Nat.add_right_cancel e'))
  intro x hx
  choose j hj using fun g => (show ∃ i, f g i = x g from hx g (Set.mem_univ g))
  let w := fun g => v g (j g)
  have hn := Nat.mul_pos (dil_pos hs w) hT
  have E := h (dil w * T) T hn hT (by simp [T, ← mul_assoc])
  have ex : (fun g : S => (ν (dil w * T) g : K)) = x := by
    funext g
    rw [dil_shift hs w hT]
    exact hj g
  have et : (fun g : S => (⟨ν (dil w * T) g % b, Nat.mod_lt _ a.maskPos⟩ : Fin b)) = τ := by
    funext g
    apply Fin.ext
    change ν (dil w * T) g % b = (τ g).val
    rw [dil_shift hs w hT]
    have hb := a.maskPos
    have aux : w g + ν T g = (τ g).val + b*(ν T g + j g) := by
      unfold w v
      rw [Nat.mul_sub_left_distrib]
      have := Nat.mul_le_mul_left (ν T g) hb
      simp only [mul_one] at *
      rw [mul_add, mul_comm b (ν T g)]
      omega
    rw [aux, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (τ g).isLt]
  unfold Weight.seq at E
  have er : (⟨(dil w * T) % M, Nat.mod_lt _ a.indexPos⟩ : Fin M) = ⟨0,a.indexPos⟩ :=
    Fin.ext (Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right (dvd_mul_right M L) _))
  rw [ite_eq_right hn.ne', ex, et, er] at E
  rw [eval_C]
  exact E

theorem mask_iff (hs : Bases S) {b D : ℕ} (a : Weight S 1 b D) :
    Periodic a.seq ↔ ∃ c : K, ∀ τ, a.A 0 τ = C c := by
  refine ⟨mask_constant hs a, ?_⟩
  rintro ⟨c,h⟩
  have E (n : ℕ) (hn : 0 < n) : a.seq n = c := by
    unfold Weight.seq
    rw [ite_eq_right hn.ne', Subsingleton.elim (⟨n % 1, Nat.mod_lt _ a.indexPos⟩ : Fin 1) 0,
      h, eval_C]
  exact ⟨1,by decide,fun n m hn hm _ => (E n hn).trans (E m hm).symm⟩

def plain (P : MvPolynomial S K) : Weight S 1 1 P.totalDegree :=
  ⟨by decide, by decide, fun _ _ => P, fun _ _ => le_rfl⟩

theorem plain_series (hs : PrimeSet S) (P : MvPolynomial S K) :
    PowerSeries.mk (plain P).seq = valuationSeries P := by
  have e (n : ℕ) (g : S) : ν n g = n.factorization g.val :=
    (Nat.factorization_def n (hs g.val g.property)).symm
  unfold valuationSeries
  apply congrArg PowerSeries.mk
  funext n
  simp only [Weight.seq, plain, e]

theorem monomials (hs : PrimeSet S) (size : S.card ≤ 2) {x : K} (hx : InDisc x)
    (a : I → S →₀ ℕ) (inj : Function.Injective a) (nz : ∀ i, a i ≠ 0) :
    AlgebraicIndependent K (fun i => valuationValue (monomial (a i) (1 : K)) (embed x)) := by
  let P i := monomial (a i) (1 : K)
  obtain ⟨_,y,vals,_,ideal⟩ := (prescribed hs size P hx).1
  have e : y = fun i => valuationValue (P i) (embed x) := by
    funext i
    rw [valuationValue_eq_germ]
    exact (vals i).tsum_eq.symm
  rw [generatorsTrivial vals (monomialClasses hs a inj nz)] at ideal
  rw [← e]
  exact algebraicIndependent_iff_ker_eq_bot.mpr ideal
end I6B
