import ArticleOne.BSeparate
noncomputable section
namespace I6B
open ArticleI
variable {S : Alphabet} {M b D k : ℕ} {e : S → ℕ} {I : Type} [Fintype I]

def Complement (a : I → Weight S M b D) (g : S) :=
  ∀ c : I → K, (∀ n m, 0 < n → 0 < m → n ≡ m [MOD M] → ν n g = ν m g →
    (∑ i, c i * (a i).seq n) = ∑ i, c i * (a i).seq m) → ∀ i, c i = 0

def copies (a : I → Weight S M b D) (z : K) (ji : Fin k × I) (n : ℕ) :=
  phase z (ji.1.val+1) n * (a ji.2).seq n

theorem copies_independent (a : I → Weight S M b D) (hs : Bases S) (norm : Normal S M e)
    (g : S) {l : ℕ} (size : k+1 ≤ g.val^l) {z : K}
    (root : IsPrimitiveRoot z (g.val^(e g+(b*(D+1)+l))))
    (comp : Complement a g) : Independent (copies (k := k) a z) := by
  intro c hp ji
  let A := fun j : Fin k => combine a (a ji.2).indexPos (a ji.2).maskPos (fun i => c (j,i))
  have E : (fun n => ∑ p, c p * copies a z p n) = phaseSum A z := by
    funext n
    rw [Fintype.sum_prod_type,phaseSum]
    apply Finset.sum_congr rfl
    intro j _
    unfold A
    rw [combine_seq,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    unfold copies
    exact mul_left_comm _ _ _
  rw [E] at hp
  have H := separate A hs norm g size root hp ji.1
  apply comp (fun i => c (ji.1,i)) _ ji.2
  intro n m hn hm q same
  simpa only [A,combine_seq] using H n m hn hm q same

theorem smaller_copies (a : I → Weight S M b D) (hs : Bases S) (norm : Normal S M e)
    (g : S) (hm : 0 < M) {l : ℕ} (size : k+1 ≤ g.val^l) {z : K}
    (root : IsPrimitiveRoot z (g.val^(e g+(b*(D+1)+l))))
    (comp : Complement a g) :
    ∃ A : Fin k × I → Weight (S.erase g.val) (M*g.val^(b*(D+1)+l)) b D,
      Independent (fun p => (A p).seq) ∧ (fun p => (A p).seq) = copies a z := by
  let r := b*(D+1)+l
  have hl := Nat.mul_pos hm (pow_pos (lt_trans Nat.zero_lt_one (hs.gt g)) r)
  choose A H using fun p : Fin k × I =>
    rotate_less (a p.2) hs g hl (dvd_mul_right _ _) (pow_div norm g r) root.pow_eq_one (p.1.val+1)
  have E : (fun p => (A p).seq) = copies a z := funext fun p => funext (H p)
  exact ⟨A,E.symm ▸ copies_independent a hs norm g size root comp,E⟩
end I6B
