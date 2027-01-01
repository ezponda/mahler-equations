import Core.Return156
noncomputable section
namespace II157
open II105 II106 II107 PowerSeries
variable {K : Type} [Field K] [CharZero K] {l q : ℕ} [Fact l.Prime]
    {I : Type} {G : I → Type}
theorem matchesJets (t : Data l q I G) (i : I) (g : G i) (hq : 2 ≤ q)
    (x : K × K) (F : Germ K) (sol : solves t i x g F) (J : ℕ)
    (Z : ℕ → ℕ → PowerSeries K) (zero : ∀ r s, coeff 0 (Z r s) = 0)
    (eq : ∀ r ≤ J, ∀ s ≤ J, Z r s = (if r = 0 ∧ s = 0 then input t K i g else 0) +
      ∑ d : ↥(alphabet t i),
        ((weight t i x d.val).toPowerSeries *
          expand (q*d.val) (by have := letter t i hq _ d.property; omega) (Z r s) +
        (if d.val = l ∧ 0 < r then (liftP K (t.B i)).toPowerSeries *
          expand (q*d.val) (by have := letter t i hq _ d.property; omega) (Z (r-1) s) else 0) +
        (if d.val = 1 ∧ 0 < s then (liftP K (t.D i)).toPowerSeries *
          expand (q*d.val) (by have := letter t i hq _ d.property; omega) (Z r (s-1)) else 0))) :
    ∀ r ≤ J, ∀ s ≤ J, hassePair r s F = Z r s := by
  intro r hr s hs
  ext n
  induction n using Nat.strong_induction_on generalizing r s with
  | h n ih =>
    by_cases hn : n = 0
    · subst n
      rw [sol.1,zero]
    rw [pairEq t i x g F sol r s,eq r hr s hs,← Finset.sum_attach]
    simp only [map_add,map_sum,Finset.attach_eq_univ]
    congr 1
    apply Finset.sum_congr rfl
    intro d _
    have big := letter t i hq _ d.property
    have nz : q*d.val ≠ 0 := by omega
    have step (p : PowerSeries K) (a b : ℕ) (ha : a ≤ J) (hb : b ≤ J) :
        coeff n (p * expand (q*d.val) nz (hassePair a b F)) =
        coeff n (p * expand (q*d.val) nz (Z a b)) := by
      rw [coeff_mul,coeff_mul]
      refine Finset.sum_congr rfl fun m hm => ?_
      have e := Finset.mem_antidiagonal.mp hm
      have lt : m.2 / (q*d.val) < n :=
        lt_of_le_of_lt (Nat.div_le_div_right (show m.2 ≤ n by omega)) (Nat.div_lt_self (by omega) big)
      rw [coeff_expand,coeff_expand,ih _ lt a ha b hb]
    simp only [pairBranch,II106.subst,dite_eq_left nz,hasse_expandParameters,map_add,
      step _ r s hr hs]
    split_ifs <;> simp only [step _ (r-1) s (by omega) hs,step _ r (s-1) hr (by omega)]
end II157
