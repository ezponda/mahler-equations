import ArticleOne.I4DescensoValue
namespace I4Descenso.Fib
open Finset
open scoped Classical

def Rays (T : Set ℕ) : Prop :=
  ∃ (A : Finset ℕ) (B : ℕ), (∀ a ∈ A, 0 < a) ∧
    ∀ n ≥ B, (n ∈ T ↔ ∃ a ∈ A, n ∈ ray a)

theorem rays (T : Set ℕ) : Tails (row T) ↔ Rays T := by
  constructor
  · intro ht
    obtain ⟨A,N,B,_,_,mem⟩ := canonical T ht
    refine ⟨A.image (fun i => idx i N),B+1,?_,?_⟩
    · intro a ha
      obtain ⟨i,_,rfl⟩ := mem_image.mp ha
      unfold idx
      positivity
    intro n hn
    obtain ⟨i,j,rfl⟩ := decompose n (by omega)
    rw [mem i j (by omega)]
    constructor
    · rintro ⟨hi,hj⟩
      exact ⟨_,mem_image_of_mem _ hi,(rayIff _ _ _ _).mpr ⟨rfl,hj⟩⟩
    · rintro ⟨a,ha,h⟩
      obtain ⟨k,hk,rfl⟩ := mem_image.mp ha
      obtain ⟨rfl,le⟩ := (rayIff _ _ _ _).mp h
      exact ⟨hk,le⟩
  rintro ⟨A,B,pos,mem⟩
  let N := B + A.sup id + 1
  have large (i j : ℕ) : i ≤ idx i j ∧ j ≤ idx i j := by
    have e := Nat.lt_two_pow_self (n := j)
    have m := Nat.mul_le_mul (show 1 ≤ 2*i+1 by omega) (le_refl (2^j))
    have l := Nat.mul_le_mul (le_refl (2*i+1)) (show 1 ≤ 2^j by omega)
    simp only [one_mul,mul_one] at m l
    unfold idx; omega
  have bd (a : ℕ) (ha : a ∈ A) : a < N := by
    have : a ≤ A.sup id := le_sup (f := id) ha
    unfold N; omega
  have bn : B ≤ N := by unfold N; omega
  refine ⟨N,?_,?_⟩
  · intro i hi j
    have ne : idx i j ∉ T := by
      intro h
      obtain ⟨a,ha,hr⟩ := (mem _ (bn.trans (hi.trans (large i j).1))).mp h
      obtain ⟨k,l,rfl⟩ := decompose a (pos _ ha).ne'
      obtain ⟨rfl,_⟩ := (rayIff _ _ _ _).mp hr
      exact (bd _ ha).not_ge (hi.trans (large i l).1)
    simpa [row,idx] using ne
  · intro i j hj
    have iff : idx i j ∈ T ↔ idx i N ∈ T := by
      rw [mem _ (bn.trans (hj.trans (large i j).2)),mem _ (bn.trans (large i N).2)]
      apply exists_congr
      intro a
      apply and_congr_right
      intro ha
      obtain ⟨k,l,rfl⟩ := decompose a (pos _ ha).ne'
      have lt := (large k l).2.trans (bd _ ha).le
      simp [rayIff,lt,lt.trans hj]
    change (if idx i j ∈ T then (1:ℤ) else 0) = (if idx i N ∈ T then 1 else 0)
    simp only [iff]

theorem classification (T : Set ℕ)
    (scalarcells : ((Function.support (o T)).Infinite ∨ (Function.support (weight T)).Infinite) →
      Transcendental ℚ ((∑' n, (o T n:ℝ)*chi n) + ∑' n, (weight T n:ℝ)*H n)) :
    IsAlgebraic ℚ (∑' n, term T n) ↔ Rays T :=
  ⟨fun h => (rays T).mp (necessary T scalarcells h),fun h => algebraic T ((rays T).mpr h)⟩

end I4Descenso.Fib
