import Lattices.Split
/-! Multiplication by the common denominator in the positive integer
monomial basis. This certifies the ordinary fraction interpretation. -/
noncomputable section
namespace Lattice
open ArticleI ShortB
open scoped Classical

def delta (n : ℕ) (j : ℕ) : K := if j = n then 1 else 0
def factor (p : ℕ) : (ℕ → K) →ₗ[K] (ℕ → K) where
  toFun f j := f j - if p ∣ j then f (j/p) else 0
  map_add' f g := by
    funext j
    simp only [Pi.add_apply]
    split <;> ring
  map_smul' c f := by
    funext j
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
    split <;> ring

def clearFactors : List ℕ → (ℕ → K) →ₗ[K] (ℕ → K)
| [] => LinearMap.id
| p::s => (clearFactors s).comp (factor p)

/-- Coefficients of X[n] times the product of (1-X[p]) for p in s outside I. -/
def numerator (I : Set ℕ) : List ℕ → ℕ → (ℕ → K)
| [], n => delta n
| p::s, n => if p ∈ I then numerator I s n
              else numerator I s n - numerator I s (n*p)

lemma clear_zero {s : List ℕ} (pr : ∀ p ∈ s, Nat.Prime p) {f : ℕ → K}
    (h0 : f 0 = 0) (h : clearFactors s f = 0) : f = 0 := by
  induction s generalizing f with
  | nil => exact h
  | cons p s ih =>
    have hp := pr p (List.mem_cons_self ..)
    have g : factor p f = 0 := ih (fun q hq => pr q (List.mem_cons_of_mem _ hq))
      (by simp [factor,h0]) h
    funext j
    change f j = 0
    induction j using Nat.strong_induction_on with
    | h j step =>
      by_cases hz : j = 0
      · exact hz ▸ h0
      have e : f j - (if p ∣ j then f (j/p) else 0) = 0 := congrFun g j
      rw [step _ (Nat.div_lt_self (Nat.pos_of_ne_zero hz) hp.one_lt)] at e
      simpa using e

lemma factor_w (n p : ℕ) (I : Set ℕ) :
    factor p (weights K I n) = weights K I n - weights K I (n*p) := by
  funext j
  change weights K I n j - (if p ∣ j then weights K I n (j/p) else 0) =
    weights K I n j - weights K I (n*p) j
  congr 1
  by_cases h : p ∣ j
  · simp only [if_pos h,weights,Nat.div_div_eq_div_mul,Nat.dvd_div_iff_mul_dvd h,
      Nat.mul_comm p n]
  · rw [if_neg h,weights,if_neg (fun e => h ((dvd_mul_left p n).trans e))]

lemma empty_w {n : ℕ} (pos : 0 < n) : weights K ∅ n = delta n := by
  funext j
  have one : ∀ d, supported ∅ d ↔ d = 1 := by
    intro d
    constructor
    · intro h
      by_contra e
      obtain ⟨p,hp,pd⟩ := Nat.exists_prime_and_dvd e
      exact h.2 p hp pd
    · rintro rfl
      exact ⟨one_ne_zero,fun p hp e => False.elim (hp.ne_one (Nat.dvd_one.mp e))⟩
  have eq : n ∣ j ∧ j/n = 1 ↔ j = n := by
    constructor
    · rintro ⟨d,h⟩
      exact (Nat.div_mul_cancel d).symm.trans (by rw [h,one_mul])
    · rintro rfl
      exact ⟨dvd_rfl,Nat.div_self pos⟩
  simp only [unweight,one,eq,delta]

theorem cleared (I : Set ℕ) (s : List ℕ) (nodup : s.Nodup)
    (pr : ∀ p ∈ s, Nat.Prime p) {n : ℕ} (pos : 0 < n) :
    clearFactors s (frac K {p | p ∈ s} I n) = numerator I s n := by
  induction s generalizing n with
  | nil => simpa [clearFactors,frac,numerator] using empty_w pos
  | cons p s ih =>
    obtain ⟨np,ns⟩ := List.nodup_cons.mp nodup
    have hp := pr p (List.mem_cons_self ..)
    have rest {m : ℕ} (hm : 0 < m) := ih ns (fun q h => pr q (List.mem_cons_of_mem _ h)) hm
    let J := I ∩ {q | q ∈ p::s}
    let T := I ∩ {q | q ∈ s}
    rw [clearFactors,LinearMap.comp_apply,frac,factor_w,numerator]
    by_cases h : p ∈ I
    · have eq : J \ {p} = T := by
        ext q
        simp only [J,T,Set.mem_sdiff,Set.mem_singleton_iff,Set.mem_inter_iff,
          Set.mem_ofPred,List.mem_cons]
        by_cases e : q = p <;> simp [e,np]
      have r : weights K J n - weights K J (n*p) = weights K T n := by
        rw [← eq]
        funext d
        exact sub_eq_of_eq_add (weights_drop (K := K) (I := J) hp ⟨h,List.mem_cons_self ..⟩ n d)
      rw [if_pos h,r]
      exact rest pos
    · have eq : J = T := by
        ext q
        simp only [J,T,Set.mem_inter_iff,Set.mem_ofPred,List.mem_cons]
        by_cases e : q = p <;> simp [e,h]
      change clearFactors s (weights K J n - weights K J (n*p)) = _
      rw [if_neg h,eq,map_sub]
      exact congrArg₂ (· - ·) (rest pos) (rest (Nat.mul_pos pos hp.pos))

theorem ordinary_relations {ι : Type} [Fintype ι] (I : ι → Set ℕ) (n : ι → ℕ)
    (s : List ℕ) (nd : s.Nodup) (pr : ∀ p ∈ s, Nat.Prime p)
    (pos : ∀ i, 0 < n i) (c : ι → K) :
    (∑ i, c i • frac K {p | p ∈ s} (I i) (n i)) = 0 ↔
    (∑ i, c i • numerator (I i) s (n i)) = 0 := by
  have eq : clearFactors s (∑ i, c i • frac K {p | p ∈ s} (I i) (n i)) =
      ∑ i, c i • numerator (I i) s (n i) := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul,cleared _ _ nd pr (pos i)]
  rw [← eq]
  exact ⟨fun h => by rw [h,map_zero],clear_zero pr (by
    simp [Finset.sum_apply,frac,unweight,supported])⟩
end Lattice
