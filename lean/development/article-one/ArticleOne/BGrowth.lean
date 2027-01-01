import ArticleOne.BForced
noncomputable section
namespace I6B

def Modest (f : ℕ → ℕ) := ∃ a : ℕ, ∀ n, f n ≤ (n+2)^a
def Exponential (f : ℕ → ℕ) := ∃ a : ℕ, ∀ n, f n ≤ 2^(a*(n+2))
def Manage (f : ℕ → ℕ) := Modest fun n => bits (f n)
variable {f g : ℕ → ℕ}

theorem Modest.mono (h : Modest f) (le : ∀ n, g n ≤ f n) : Modest g := by
  obtain ⟨a,p⟩ := h
  exact ⟨a,fun n => (le n).trans (p n)⟩

theorem Modest.const (c : ℕ) : Modest fun _ => c :=
  ⟨c,fun n => Elim.binary c |>.trans (Nat.pow_le_pow_left (by omega) _)⟩

theorem Modest.arg : Modest fun n => n+2 := ⟨1,by simp⟩

theorem Modest.mul (p : Modest f) (q : Modest g) : Modest fun n => f n*g n := by
  obtain ⟨a,h⟩ := p
  obtain ⟨b,k⟩ := q
  exact ⟨a+b,fun n => by rw [pow_add]; exact Nat.mul_le_mul (h n) (k n)⟩

theorem Modest.add (p : Modest f) (q : Modest g) : Modest fun n => f n+g n := by
  obtain ⟨a,h⟩ := p
  obtain ⟨b,k⟩ := q
  refine ⟨max a b+1,fun n => ?_⟩
  have E := (h n).trans (Nat.pow_le_pow_right (by omega) (le_max_left a b))
  have F := (k n).trans (Nat.pow_le_pow_right (by omega) (le_max_right a b))
  rw [pow_succ]; nlinarith

theorem Modest.pow (p : Modest f) (m : ℕ) : Modest fun n => f n ^ m := by
  obtain ⟨a,h⟩ := p
  exact ⟨a*m,fun n => by rw [pow_mul]; exact Nat.pow_le_pow_left (h n) _⟩

theorem Modest.eval (p : Modest f) (P : Polynomial ℕ) : Modest fun n => P.eval (f n) := by
  induction P using Polynomial.induction_on' with
  | add P Q a b => simpa only [Polynomial.eval_add] using a.add b
  | monomial i c => simpa only [Polynomial.eval_monomial] using (Modest.const c).mul (p.pow i)

theorem Modest.exp (p : Modest f) : Exponential f := by
  obtain ⟨a,h⟩ := p
  refine ⟨a,fun n => (h n).trans ?_⟩
  rw [mul_comm,pow_mul]
  exact Nat.pow_le_pow_left (Elim.binary _) _

theorem Exponential.mono (h : Exponential f) (le : ∀ n, g n ≤ f n) : Exponential g := by
  obtain ⟨a,p⟩ := h
  exact ⟨a,fun n => (le n).trans (p n)⟩

theorem Exponential.const (c : ℕ) : Exponential fun _ => c := (Modest.const c).exp

theorem Exponential.geom (c : ℕ) : Exponential fun n => c^(n+2) :=
  ⟨c,fun n => by rw [pow_mul]; exact Nat.pow_le_pow_left (Elim.binary _) _⟩

theorem Exponential.mul (p : Exponential f) (q : Exponential g) : Exponential fun n => f n*g n := by
  obtain ⟨a,h⟩ := p
  obtain ⟨b,k⟩ := q
  exact ⟨a+b,fun n => by rw [add_mul,pow_add]; exact Nat.mul_le_mul (h n) (k n)⟩

theorem Exponential.add (p : Exponential f) (q : Exponential g) : Exponential fun n => f n+g n := by
  obtain ⟨a,h⟩ := p
  obtain ⟨b,k⟩ := q
  refine ⟨a+b+1,fun n => ?_⟩
  have E := (h n).trans (Nat.pow_le_pow_right (by decide : 0 < 2)
    (Nat.mul_le_mul_right (n+2) (Nat.le_add_right a b)))
  have F := (k n).trans (Nat.pow_le_pow_right (by decide : 0 < 2)
    (Nat.mul_le_mul_right (n+2) (Nat.le_add_left b a)))
  apply le_trans _ (Nat.pow_le_pow_right (by decide : 0 < 2)
    (show (a+b)*(n+2)+1 ≤ (a+b+1)*(n+2) by rw [Nat.succ_mul];omega))
  rw [pow_succ 2 ((a+b)*(n+2))]; dsimp; omega

theorem Exponential.pow (p : Exponential f) (m : ℕ) : Exponential fun n => f n ^ m := by
  obtain ⟨a,h⟩ := p
  exact ⟨a*m,fun n => by rw [mul_right_comm,pow_mul]; exact Nat.pow_le_pow_left (h n) _⟩

theorem bits_of_le {x a : ℕ} (h : x ≤ 2^a) : bits x ≤ a+1 := by
  apply (bits_mono h).trans
  simp [bits,Nat.log_pow]

theorem Exponential.linear (p : Exponential f) :
    ∃ a : ℕ, ∀ n, bits (f n) ≤ a*(n+2) := by
  obtain ⟨a,h⟩ := p
  exact ⟨a+1,fun n => (bits_of_le (h n)).trans (by rw [add_mul];omega)⟩

theorem Exponential.manage (p : Exponential f) : Manage f := by
  obtain ⟨a,h⟩ := p.linear
  exact ((Modest.const a).mul Modest.arg).mono h

theorem Manage.bound (p : Modest f) (h : ∀ n, g n ≤ 2^(f n)) : Manage g :=
  (p.add (Modest.const 1)).mono fun n => bits_of_le (h n)

theorem Manage.const (c : ℕ) : Manage fun _ => c := (Exponential.const c).manage

theorem Manage.mul (p : Manage f) (q : Manage g) : Manage fun n => f n*g n :=
  Manage.bound (Modest.add p q) fun _ => Elim.bin_mul (bits_le _) (bits_le _)

theorem Manage.add (p : Manage f) (q : Manage g) : Manage fun n => f n+g n := by
  apply Manage.bound ((Modest.add p q).add (Modest.const 1))
  intro n
  have E := (bits_le (f n)).trans (Nat.pow_le_pow_right (by decide : 0 < 2)
    (Nat.le_add_right _ (bits (g n))))
  have F := (bits_le (g n)).trans (Nat.pow_le_pow_right (by decide : 0 < 2)
    (Nat.le_add_left _ (bits (f n))))
  rw [pow_succ]; omega

theorem Manage.pow (p : Manage f) (q : Modest g) : Manage fun n => f n ^ g n :=
  Manage.bound (Modest.mul p q) fun n => by rw [pow_mul]; exact Nat.pow_le_pow_left (bits_le _) _

theorem Manage.fixed (p : Manage f) (m : ℕ) : Manage fun n => f n ^ m := p.pow (Modest.const m)

theorem Modest.fact (p : Modest f) : Manage fun n => (f n).factorial :=
  Manage.bound (p.mul p) fun n => by
    rw [pow_mul]
    exact (Nat.factorial_le_pow _).trans (Nat.pow_le_pow_left (Elim.binary _) _)
end I6B
