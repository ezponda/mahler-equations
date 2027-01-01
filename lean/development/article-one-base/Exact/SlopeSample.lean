import Exact.PositiveContact
import Exact.SingletonContact

/-! Integer scales at levels divisible by the edge denominator.
The lower-degree test and both upper bounds use the same rotation. -/
noncomputable section
namespace ArticleI
variable {Y I : Type} [Fintype I] {y : Y → Series} {x : I → Series} {p : ℕ}

def slopeSample (p : ℕ) (y : Y → Series) (x : I → Series) :=
  ∃ b c : ℕ, 2 ≤ b ∧ 0 < c ∧ ∀ A : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∃ (g : Rot p) (D E : Series) (s : ℕ), A*s ≤ b^n ∧
      clearsAt g y s D ∧ clearsAt g x (c*b^n) E ∧
      rowTestZ (b^n/c) (fun i => increment (x i) g)

theorem powerWindow {b t : ℕ} (a : 2 ≤ b) (pos : 0 < t) :
    ∃ n : ℕ, t ≤ b^n ∧ b^n ≤ b*t := by
  have ex : ∃ n : ℕ, t ≤ b^n :=
    ⟨t,(Nat.lt_two_pow_self (n:=t)).le.trans (Nat.pow_le_pow_left a _)⟩
  refine ⟨Nat.find ex,Nat.find_spec ex,?_⟩
  cases e : Nat.find ex with
  | zero => rw [pow_zero];exact Nat.mul_pos (by omega) pos
  | succ j =>
    have u := Nat.find_min ex (show j < Nat.find ex by omega)
    rw [pow_succ']
    exact Nat.mul_le_mul_left _ (by omega)

omit [Fintype I] in
theorem clearsRaise {h H : ℕ} {D : Series} {g : Rot p} (a : clearsAt g x h D) (le : h ≤ H) :
    clearsAt g x H D := by
  have up {u : Series} (e : shortZ h u) : shortZ H u := by
    obtain ⟨P,hp,rfl⟩ := e
    exact ⟨P,hp.trans le,rfl⟩
  exact ⟨a.1,up a.2.1,fun i => up (a.2.2 i)⟩

theorem sampleStep (sample : slopeSample p y x) : positiveStep p y x := by
  obtain ⟨b,c,hb,hc,choose⟩ := sample
  intro L
  let k := (L+1)*c
  have pk : 0 < k := Nat.mul_pos (Nat.succ_pos _) hc
  have pb : 0 < b := by omega
  obtain ⟨N,make⟩ := choose (b*k)
  refine ⟨c*(b*k),b^N,?_⟩
  intro h high
  obtain ⟨n,lo,hi⟩ := powerWindow hb (Nat.mul_pos pk (Nat.succ_pos h))
  have large : N ≤ n := by
    by_contra! e
    exact Nat.not_succ_le_self h ((Nat.le_mul_of_pos_left h.succ pk).trans
      (lo.trans ((Nat.pow_le_pow_right pb e.le).trans high)))
  obtain ⟨g,D,E,s,t,u,v,w⟩ := make n large
  rw [← mul_assoc] at hi
  refine ⟨g,D,E,clearsRaise u (Nat.le_of_mul_le_mul_left (t.trans hi) (Nat.mul_pos pb pk)),
    clearsRaise v ?_,rowRaise w ?_⟩
  · rw [mul_assoc c];exact Nat.mul_le_mul_left c hi
  apply (Nat.le_div_iff_mul_le hc).mpr
  apply le_trans _ lo
  unfold k
  rw [mul_right_comm L]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_succ L))
end ArticleI
