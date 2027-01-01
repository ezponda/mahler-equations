import ArticleOne.BCRT
noncomputable section
namespace I6B
open ArticleI MvPolynomial
variable {S : Alphabet} {M b D : ℕ}

def Weight.read (a : Weight S M b D) (n : ℕ) (v : S → ℕ) : K :=
  eval (fun g => (v g : K)) (a.A ⟨n % M,Nat.mod_lt _ a.indexPos⟩
    (fun g => ⟨v g % b,Nat.mod_lt _ a.maskPos⟩))

theorem Weight.at_pos (a : Weight S M b D) {n : ℕ} (hn : 0 < n) :
    a.seq n = a.read n (ν n) := by
  rw [Weight.seq,ite_eq_right hn.ne']; rfl

theorem Weight.residue (a : Weight S M b D) {n m : ℕ} (h : n ≡ m [MOD M]) (v : S → ℕ) :
    a.read n v = a.read m v := by
  unfold read
  rw [show (⟨n%M,Nat.mod_lt _ a.indexPos⟩ : Fin M) = ⟨m%M,Nat.mod_lt _ a.indexPos⟩ from Fin.ext h]

def line (P : MvPolynomial S K) (v : S → ℕ) (g : S) : Polynomial K :=
  ∑ d ∈ P.support, Polynomial.C (P.coeff d *
    ∏ i ∈ Finset.univ.erase g, (v i : K) ^ d i) * Polynomial.X ^ d g

theorem line_deg (P : MvPolynomial S K) (v : S → ℕ) (g : S) :
    (line P v g).natDegree ≤ P.totalDegree := by
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro d hd
  apply (Polynomial.natDegree_C_mul_le _ _).trans
  rw [Polynomial.natDegree_X_pow]
  exact (le_degreeOf_of_mem_support g hd).trans (degreeOf_le_totalDegree P g)

theorem line_eval (P : MvPolynomial S K) (v : S → ℕ) (g : S) (s : ℕ) :
    (line P v g).eval (s : K) = eval (fun i => (Function.update v g s i : K)) P := by
  rw [line, Polynomial.eval_finsetSum, eval_eq']
  apply Finset.sum_congr rfl
  intro d _
  rw [Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,Polynomial.eval_X,
    ← Finset.prod_erase_mul _ _ (Finset.mem_univ g), Function.update_self,mul_assoc]
  congr 2
  apply Finset.prod_congr rfl
  intro i hi
  rw [Function.update_of_ne (Finset.mem_erase.mp hi).1]

theorem interpolate (a : Weight S M b D) (n : ℕ) (v : S → ℕ) (g : S)
    (s t : ℕ) (ht : t ≡ s [MOD b]) (c : K)
    (h : ∀ j, j ≤ D → a.read n (Function.update v g (t+b*j)) = c) :
    a.read n (Function.update v g s) = c := by
  let P := a.A ⟨n%M,Nat.mod_lt _ a.indexPos⟩
    (fun i => ⟨Function.update v g s i % b,Nat.mod_lt _ a.maskPos⟩)
  have E (u : ℕ) (hu : u ≡ s [MOD b]) :
      (line P v g).eval (u : K) = a.read n (Function.update v g u) := by
    rw [line_eval]
    unfold Weight.read P
    congr 2
    funext i
    apply Fin.ext
    by_cases hi : i = g
    · subst i; simp only [Function.update_self]; exact hu.symm
    · simp only [Function.update_of_ne hi]
  have F : line P v g = Polynomial.C c := by
    apply Polynomial.eq_of_degrees_lt_of_eval_index_eq (v := fun j : ℕ => ((t+b*j : ℕ) : K))
      (Finset.range (D+1))
    · intro i _ j _ eq
      exact Nat.eq_of_mul_eq_mul_left a.maskPos
        (Nat.add_left_cancel (Nat.cast_injective (R := K) eq))
    · apply Polynomial.degree_le_natDegree.trans_lt
      rw [Finset.card_range]
      have hd : (line P v g).natDegree ≤ D := (line_deg P v g).trans (a.bound _ _)
      exact_mod_cast Nat.lt_succ_of_le hd
    · apply Polynomial.degree_le_natDegree.trans_lt
      rw [Finset.card_range,Polynomial.natDegree_C]
      exact_mod_cast Nat.zero_lt_succ D
    · intro j hj
      rw [E _ (show t+b*j ≡ s [MOD b] from
        Nat.ModEq.trans (by simp [Nat.ModEq]) ht), Polynomial.eval_C]
      exact h j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
  rw [← E s (Nat.ModEq.refl _), F, Polynomial.eval_C]
end I6B
