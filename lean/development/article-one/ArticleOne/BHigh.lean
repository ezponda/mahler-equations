import ArticleOne.BDiff
import ArticleOne.BStep
import ArticleOne.BExtract
noncomputable section
namespace I6B
open ArticleI
open scoped Classical
variable {S : Alphabet} {M b D l e N n : ℕ}

theorem shift_single (hs : Bases S) (g : S) (hn : 0 < n) (k : ℕ) :
    ν (g.val^k*n) = Function.update (ν n) g (ν n g + k) := by
  funext i
  have gp : 0 < g.val := by have := hs.gt g; omega
  by_cases h : i = g
  · subst i
    rw [Function.update_self]
    simpa [ν,add_comm] using shift (hs.gt g) (by decide : 0 < 1) hn (Nat.coprime_one_right _) k
  rw [Function.update_of_ne h]
  simpa [ν] using shift (hs.gt i) (pow_pos gp k) hn ((hs.cop h).pow_right k) 0

def diffCoeff (D k : ℕ) : ℤ := (-1 : ℤ) ^ (D+1-k) * (D+1).choose k

theorem high_diff (a : Weight S M b D) (hs : Bases S) (g : S)
    (eq : M = g.val ^ e * N) (co : g.val.Coprime N)
    (step : g.val ^ l ≡ 1 [MOD N]) (bl : b ∣ l)
    (hn : 0 < n) (dv : g.val ^ e ∣ n) :
    ∑ k ∈ Finset.range (D+1+1), diffCoeff D k • a.seq (g.val^(l*k)*n) = 0 := by
  let P := a.A ⟨n%M,Nat.mod_lt _ a.indexPos⟩
    (fun i => ⟨ν n i % b,Nat.mod_lt _ a.maskPos⟩)
  refine Eq.trans (Finset.sum_congr rfl ?_) (line_diff P (a.bound _ _) (ν n) g (ν n g) l)
  intro k _
  have gp : 0 < g.val := by have := hs.gt g; omega
  have r : g.val^(l*k)*n ≡ n [MOD M] := by
    rw [eq,← Nat.modEq_and_modEq_iff_modEq_mul (co.pow_left _)]
    refine ⟨(Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right dv _)).trans
      (Nat.modEq_zero_iff_dvd.mpr dv).symm,?_⟩
    rw [pow_mul]
    simpa using (step.pow k).mul_right n
  rw [a.at_pos (by positivity),a.residue r,shift_single hs g hn]
  unfold Weight.read P diffCoeff
  congr 3
  funext i
  apply Fin.ext
  by_cases hi : i = g
  · subst i
    simp only [Function.update_self]
    simp [Nat.add_mod,Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left bl k)]
  simp only [Function.update_of_ne hi]

def delta (D l G : ℕ) (u : ℕ → K) (m : ℕ) :=
  ∑ k ∈ Finset.range (D+1+1), diffCoeff D k • liftSeq (G^(l*(D+1-k))) u m

theorem delta_zero (a : Weight S M b D) (hs : Bases S) (g : S)
    (eq : M = g.val ^ e * N) (co : g.val.Coprime N)
    (step : g.val ^ l ≡ 1 [MOD N]) (bl : b ∣ l)
    (hn : 0 < n) (dv : g.val ^ (e+l*(D+1)) ∣ n) :
    delta D l g.val a.seq n = 0 := by
  rw [add_comm,pow_add] at dv
  obtain ⟨m,rfl⟩ := dv
  rw [mul_assoc] at hn ⊢
  have gp : 0 < g.val := by have := hs.gt g; omega
  refine Eq.trans (Finset.sum_congr rfl ?_)
    (high_diff a hs g eq co step bl (Nat.pos_of_mul_pos_left hn) (dvd_mul_right _ _))
  intro k hk
  have le : k ≤ D+1 := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  have E : g.val^(l*(D+1)) = g.val^(l*(D+1-k))*g.val^(l*k) := by
    rw [← pow_add,← Nat.left_distrib,Nat.sub_add_cancel le]
  rw [E,mul_assoc]
  simp [liftSeq,Nat.mul_div_cancel_left _ (pow_pos gp _)]
end I6B
