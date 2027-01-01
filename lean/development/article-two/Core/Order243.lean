import Core.Geometry243
noncomputable section
namespace II243
open II242 WittVector Finset
open scoped Classical
variable {K : Type} [Field K] {l n : ℕ} [hp : Fact l.Prime] [CharP K l]
local notation "I" => Fin n
structure Form (K : Type) [Field K] (n l : ℕ) [Fact l.Prime] where
  level : Fin n → ℕ
  order : Fin n → ℕ
  pos : Fin n → ℕ
  q : K
  nq : q ≠ 0
  a : Fin n → K
  b : Fin n → K
  na : ∀ i, a i ≠ 0
  nb : ∀ i, b i ≠ 0
  short : Fin n → WittVector l K
  long : Fin n → WittVector l K
  hs : ∀ i, (short i).coeff 0 = q^order i * a i
  hl : ∀ i, (long i).coeff 0 = (q*l)^order i * b i
  wire : Fin n → ℕ → Option (Fin n)
  self : ∀ i, wire i (level i) = some i
  digits : ∀ i k j, wire i k = some j → level j = k ∧ order j = order i
  extra : Fin n → ℕ
  coef : ∀ i, Fin (extra i) → WittVector l K
  input : ∀ i, Fin (extra i) → ℕ → Option (Fin n)
  twist : ∀ i, Fin (extra i) → Bool
  chain : ∀ i t k j, input i t k = some j → level j = k ∧ order j ≤ order i
  off : ∀ i t j, input i t (level i) = some j → order j = order i →
    pos i ≠ pos j + 1 → (coef i t).coeff 0 = 0
variable (f : Form K n l)
def stride (a : I → ℕ) := univ.sup a + 1
theorem below (a : I → ℕ) (i : I) : a i < stride a := Nat.lt_succ_of_le (le_sup (mem_univ i))
theorem lex (a b : ℕ) (x : I → ℕ) (i j : I) (h : a < b) :
    a * stride x + x i < b * stride x + x j := by
  have H := Nat.mul_le_mul_right (stride x) (show a+1 ≤ b from h)
  rw [Nat.succ_mul] at H
  have := below x i
  omega
def rank (i : I) := f.level i * stride f.order + f.order i
def lay (c : I → WittVector l K) : Layout K n l where
  level := f.level
  height i := rank f i * stride f.pos + f.pos i
  a := f.short
  b := f.long
  nz i := by rw [f.hs];exact mul_ne_zero (pow_ne_zero _ f.nq) (f.na i)
  c := c
  wire := f.wire
  self := f.self
  extra := f.extra
  coef := f.coef
  input := f.input
  twist := f.twist
theorem scalar (c : I → WittVector l K) (i : I) : lit (lay f c) i ↔ f.order i = 0 := by
  change (f.long i).coeff 0 ≠ 0 ↔ _
  rw [f.hl]
  by_cases h : f.order i = 0 <;> simp [h,f.nb,zero_pow]
theorem ordered (c : I → WittVector l K) : valid (lay f c) := by
  have pre (i j) (e : f.level j < f.level i) (h : f.order j ≤ f.order i) :
      prior (lay f c) i j :=
    ⟨lex _ _ f.pos j i (lex _ _ f.order j i e),fun z =>
      (scalar f c _).mpr (Nat.eq_zero_of_le_zero (h.trans_eq ((scalar f c _).mp z)))⟩
  refine ⟨?_,?_,?_⟩
  · intro i k hk j hj
    obtain ⟨e,o⟩ := f.digits i k j hj
    exact pre i j (e.trans_lt hk) o.le
  · intro i t k hk j hj
    obtain ⟨e,o⟩ := f.chain i t k j hj
    exact pre i j (e.trans_lt hk) o
  intro i t nz j hj
  obtain ⟨e,o⟩ := f.chain i t (f.level i) j hj
  refine ⟨?_,fun z => (scalar f c _).mpr (Nat.eq_zero_of_le_zero (o.trans_eq ((scalar f c _).mp z)))⟩
  rcases o.eq_or_lt with E|lt
  · have H := not_not.mp (mt (f.off _ _ _ hj E) nz)
    change rank f j * _ + f.pos j < rank f i * _ + f.pos i
    unfold rank
    rw [e,E,H]
    omega
  apply lex
  unfold rank
  rw [e]
  omega
theorem geometry (c : I → WittVector l K) : Properties (lay f c) := geometric _ (ordered f c)
end II243
