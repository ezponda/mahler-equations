import Core.Count250
noncomputable section
namespace II250
open II175 Finset
open scoped Classical
variable {C : Type} [Field C] {q p m n t : ℕ} {x : Cˣ}
def clock (N a r v : ℕ) : ℚ := ∑ j ∈ range N, if N*a ≤ j*a+r+v then (1:ℚ) else 0
theorem integral (N a r v : ℕ) : ∃ z : ℤ, clock N a r v = z := by
  refine ⟨∑ j ∈ range N, if N*a ≤ j*a+r+v then (1:ℤ) else 0,?_⟩
  simp [clock]
theorem elapsed (hx : Period q x t) (A B : Cˣ → ℚ)
    (ca : clean q (x^m) t A) (cb : clean q (x^n) t B)
    (u : Cˣ →₀ ℚ) (eq : ∀ y, A (y^m) - B (y^n) = u (y^q) - u y)
    (hp : p.Prime) (hq : 0 < q) (hm : 0 < m) (hn : 0 < n)
    (N : ℕ) (z : Cˣ) (hz : orderOf z = p^(N*q.factorization p)) (r : ℕ)
    (out : trace q x t u (z^(p^r)) = 0) :
    let a := q.factorization p
    trace q x t u 1 = (clock N a r (m.factorization p) - clock N a r (n.factorization p)) *
      trace q (x^m) t A 1 := by
  intro a
  have E := path hx A B ca cb u eq 1 ⟨0,by simp⟩
  simp at E
  have same : trace q (x^n) t B 1 = trace q (x^m) t A 1 := by linear_combination E
  let y (j : ℕ) := z^(p^r*q^j)
  have last : y N = 1 := by
    apply (hit hp hq z hz r N 1 one_pos).mpr (by omega) |> fun e => by simpa [y] using e
  have step (j : ℕ) : y (j+1) = y j ^ q := by simp [y,pow_succ,mul_assoc,pow_mul]
  have killed (j : ℕ) : ∃ h : ℕ, y j ^ (q^h) = 1 := by
    refine ⟨N,?_⟩
    unfold y
    rw [← pow_mul,mul_right_comm,pow_mul]
    change y N ^ _ = _
    rw [last,one_pow]
  have e := sum_range_sub (fun j => trace q x t u (y j)) N
  rw [last,show y 0 = z^(p^r) by simp [y],out,sub_zero] at e
  rw [← e,clock,clock,sub_mul,sum_mul,sum_mul,← sum_sub_distrib]
  apply sum_congr rfl
  intro j _
  rw [step,path hx A B ca cb u eq _ (killed j),same]
  unfold y a
  simp only [hit hp hq z hz r j m hm,hit hp hq z hz r j n hn,ite_mul,one_mul,zero_mul]
end II250
