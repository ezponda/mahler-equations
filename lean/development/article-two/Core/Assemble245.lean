import Core.Scalar244
noncomputable section
namespace II245
open II242 II243 II244 WittVector
open scoped Classical
abbrev Mat (n : ℕ) (R : Type) := Matrix (Fin n) (Fin n) R
structure Block (K : Type) [Field K] (l : ℕ) [Fact l.Prime] [CharP K l] where
  n : ℕ
  i : Fin n
  M : Mat n (WittVector l K)
  N : Mat n (WittVector l K)
  V : Mat n K
  inv : M * N = 1
  tw : (red (l:=l) (K:=K)).mapMatrix M * V =
    (_root_.frobenius K l).mapMatrix ((red (l:=l) (K:=K)).mapMatrix M)
  a : K
  b : K
  d : K
  q : K
  na : a ≠ 0
  nb : b ≠ 0
  nq : q ≠ 0
  j : ℕ
  r : ℕ
  S : ℕ → Mat n (WittVector l K)
  L : ℕ → Mat n (WittVector l K)
  hs : ∀ s, (red (l:=l) (K:=K)).mapMatrix (S s) = sh a d q j r s • (1 : Mat n K)
  hl : ∀ s, (red (l:=l) (K:=K)).mapMatrix (L s) = lg (l:=l) b q j r s • V
variable {K : Type} [Field K] {l n : ℕ} [hp : Fact l.Prime] [CharP K l]
namespace Block
variable (B : Block K l)
def entry (s : ℕ) (k : Fin B.n) (g : Bool) :=
  if g then (B.M * B.L s * ((WittVector.frobenius (p:=l) (R:=K)).mapMatrix B.N)) B.i k
  else (B.M * B.S s * B.N) B.i k
theorem head (s : ℕ) (k : Fin B.n) (g : Bool) :
    (B.entry s k g).coeff 0 = if B.i = k then
      if g then lg (l:=l) B.b B.q B.j B.r s else sh B.a B.d B.q B.j B.r s else 0 := by
  obtain ⟨u,v⟩ := heads B.M B.N B.V B.inv B.tw (B.S s) (B.L s) B.a B.b B.d B.q
    B.j B.r s (B.hs s) (B.hl s)
  cases g
  · have H := congrArg (fun A => A B.i k) u
    simp only [Matrix.smul_apply,Matrix.one_apply,smul_eq_mul,mul_ite,mul_one,mul_zero] at H
    exact H
  have H := congrArg (fun A => A B.i k) v
  simp only [Matrix.smul_apply,Matrix.one_apply,smul_eq_mul,mul_ite,mul_one,mul_zero] at H
  exact H
def prev :=
  if B.r = 0 then 0 else B.entry (B.r-1) B.i false
theorem prevHead : B.prev.coeff 0 = if B.r = 0 then 0 else B.q^B.j*B.d := by
  unfold prev
  split
  · simp
  · next h => simp [head,sh,show B.r ≠ B.r-1 by omega,Nat.sub_add_cancel (Nat.pos_of_ne_zero h)]
inductive Other (g : Bool) : WittVector l K → Prop
  | extra (w : WittVector l K) : Other g (l*w)
  | branch (s : ℕ) (k : Fin B.n) (ns : B.i = k → B.r ≠ s)
      (np : B.i = k → g = false → B.r ≠ s+1) : Other g (B.entry s k g)
theorem gone (g : Bool) {w : WittVector l K} (h : B.Other g w) : w.coeff 0 = 0 := by
  cases h with
  | extra v =>
    change (red (K:=K) (l:=l)) ((l:WittVector l K)*v) = 0
    rw [map_mul,map_natCast,CharP.cast_eq_zero,zero_mul]
  | branch s k ns np =>
    rw [head]
    by_cases h : B.i = k
    · cases g
      · simp [h,sh,ns h,np h rfl]
      simp [h,lg,ns h]
    simp [h]
end Block
structure System (K : Type) [Field K] (l n : ℕ) [Fact l.Prime] [CharP K l] where
  B : Fin n → Block K l
  q : K
  nz : q ≠ 0
  same : ∀ i, (B i).q = q
  level : Fin n → ℕ
  wire : Fin n → ℕ → Option (Fin n)
  self : ∀ i, wire i (level i) = some i
  digits : ∀ i k j, wire i k = some j → level j = k ∧ (B j).j = (B i).j
  extra : Fin n → ℕ
  pred : ∀ i, Fin (extra i)
  coef : ∀ i, Fin (extra i) → WittVector l K
  input : ∀ i, Fin (extra i) → ℕ → Option (Fin n)
  twist : ∀ i, Fin (extra i) → Bool
  chain : ∀ i t k j, input i t k = some j → level j = k ∧ (B j).j ≤ (B i).j
  shift : ∀ i, coef i (pred i) = (B i).prev ∧ twist i (pred i) = false ∧
    ∀ j, input i (pred i) (level i) = some j → (B i).r = (B j).r+1
  scalarTerms : ∀ i t, t ≠ pred i → (B i).j = 0 → (B i).Other (twist i t) (coef i t)
  branches : ∀ i t, t ≠ pred i → ∀ j, input i t (level i) = some j →
    (B j).j = (B i).j → (B i).Other (twist i t) (coef i t)
variable (u : System K l n)
def form : Form K n l where
  level := u.level
  order i := (u.B i).j
  pos i := (u.B i).r
  q := u.q
  nq := u.nz
  a i := (u.B i).a
  b i := (u.B i).b
  na i := (u.B i).na
  nb i := (u.B i).nb
  short i := (u.B i).entry (u.B i).r (u.B i).i false
  long i := (u.B i).entry (u.B i).r (u.B i).i true
  hs i := by simp [Block.head,sh,u.same]
  hl i := by simp [Block.head,lg,u.same]
  wire := u.wire
  self := u.self
  digits := u.digits
  extra := u.extra
  coef := u.coef
  input := u.input
  twist := u.twist
  chain := u.chain
  off := by
    intro i t j hj eq ne
    by_cases h : t = u.pred i
    · subst t
      exact False.elim (ne ((u.shift i).2.2 _ hj))
    exact (u.B i).gone _ (u.branches i t h j hj eq)
variable (c : Fin n → WittVector l K)
theorem maps : Properties (lay (form u) c) := geometry _ _
theorem positive (i : Fin n) (h : (u.B i).j ≠ 0) (x : Fin n → K) :
    let p := lay (form u) c
    run p x i = (u.q^(u.B i).j * (u.B i).a)^(l^u.level i) * x i +
      run p (mask p x i) i := by
  intro p
  rw [principal p (ordered _ _)]
  simp [lead,p,lay,Form.hs,Form.hl,form,Block.head,sh,lg,u.same,
    zero_pow h,zero_pow (pow_ne_zero _ hp.out.ne_zero)]
theorem scalar (i : Fin n) (hi : (u.B i).j = 0)
    (x z : Fin n → K)
    (low : ∀ j, u.level j < u.level i → (u.B j).j = 0 → x j = z j) :
    let s := u.level i
    let B := u.B i
    let prev := u.input i (u.pred i) s
    let p := lay (form u) c
    run p x i - run p z i =
      B.a^(l^s)*(x i-z i) + B.b^(l^s)*(x i^l-z i^l) +
        (if B.r = 0 then 0 else B.d)^(l^s)*((prev.map x).getD 0-(prev.map z).getD 0) := by
  apply scalarRow (form u) c i hi x z low _ _ (u.pred i) _ rfl (u.shift i).2.1
  swap
  · change (u.coef i (u.pred i)).coeff 0 = _
    rw [(u.shift i).1,Block.prevHead,hi,pow_zero,one_mul]
  exact fun t ne => (u.B i).gone _ (u.scalarTerms i t ne hi)
end II245
