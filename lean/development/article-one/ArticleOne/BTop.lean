import ArticleOne.BTaylor
noncomputable section
namespace I6B
open ArticleI MvPolynomial
variable {S : Alphabet} {M b D Q h : ℕ} {e : S → ℕ} {I : Type} [Fintype I]

abbrev Poly (I : Type) := MvPolynomial I (PowerSeries K)
def Short (h : ℕ) (P : Poly I) := ∀ m, Low h (P.coeff m)

theorem low_expand {f : PowerSeries K} (l : Low h f) :
    f = ∑ r ∈ Finset.range (h+1), PowerSeries.C (PowerSeries.coeff r f) * PowerSeries.X^r := by
  apply PowerSeries.ext
  intro n
  rw [map_sum]
  simp only [PowerSeries.coeff_C_mul,PowerSeries.coeff_X_pow,mul_ite,mul_one,mul_zero,
    Finset.sum_ite_eq,Finset.mem_range]
  split
  · rfl
  · exact l n (by omega)

omit [Fintype I] in
theorem leading_derivative (P : Poly I) (d : 0 < P.totalDegree) :
    ∃ (m : I →₀ ℕ) (i : I), P.totalDegree = Finsupp.degree m + 1 ∧
      (pderiv i P).coeff m ≠ 0 := by
  have hn : P ≠ 0 := by intro z; simp [z] at d
  obtain ⟨u,hu,eq⟩ := Finset.exists_mem_eq_sup P.support (support_nonempty.mpr hn)
    (fun s => s.sum fun _ e => e)
  change P.totalDegree = Finsupp.degree u at eq
  have un : u ≠ 0 := by intro z; rw [z,map_zero] at eq; omega
  obtain ⟨i,hi⟩ := Finsupp.support_nonempty_iff.mpr un
  let m := u - Finsupp.single i 1
  have E : m + Finsupp.single i 1 = u := tsub_add_cancel_of_le
    (Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi)))
  refine ⟨m,i,by rw [eq,← E,map_add,Finsupp.degree_single],?_⟩
  rw [coeff_pderiv,E]
  exact mul_ne_zero (mem_support_iff.mp hu) (by
    intro z
    have H := congrArg PowerSeries.constantCoeff z
    rw [map_add,map_natCast,map_one,map_zero,← Nat.cast_succ] at H
    exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _) H)

omit [Fintype I] in
theorem deriv_short {P : Poly I} (l : Short h P) (i : I) : Short h (pderiv i P) := by
  intro m n hn
  rw [coeff_pderiv,← Nat.cast_succ,PowerSeries.coeff_mul_natCast,l _ _ hn,zero_mul]

def rest (a : I → Weight S M b D) (Q : ℕ) (i : I) :=
  PowerSeries.mk (cut Q (a i).seq)

def table (P : Poly I) (m : I →₀ ℕ) (r : ℕ) (i : I) :=
  PowerSeries.coeff r ((pderiv i P).coeff m)

theorem linear_series (a : I → Weight S M b D) {P : Poly I} (l : Short h P) (m : I →₀ ℕ) :
    (linearPart (rest a Q) P).coeff m = gradientSeries a (table P m) h Q := by
  rw [linearPart,coeff_sum,gradientSeries,Finset.sum_comm (s := Finset.range (h+1))]
  apply Finset.sum_congr rfl
  intro i _
  rw [coeff_C_mul,low_expand (deriv_short l i m),Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r _
  unfold rest table
  ring

theorem top_section (a : I → Weight S M b D) (hs : Bases S) (norm : Normal S M e)
    (g : S) (one : ∀ i : S, i = g) (hi : Independent fun i => (a i).seq)
    (P : Poly I) (l : Short h P) (d : 0 < P.totalDegree) :
    ∃ s j : ℕ, e g ≤ s ∧ h < g.val^s ∧ g.val^s ≤ g.val*(h+1)*M ∧
      h < j ∧ j < g.val^(s+b*(D+1)) ∧
      let L := g.val^(s+b*(D+1))
      let F := move (rest a L) P
      let A := (1-PowerSeries.X^(L*M) : PowerSeries K)^P.totalDegree
      (∃ m, P.totalDegree = Finsupp.degree m + 1 ∧ sect L j (A * F.coeff m) ≠ 0) ∧
      (∀ m, P.totalDegree ≤ Finsupp.degree m → sect L j (A * F.coeff m) = 0) := by
  obtain ⟨m,i,eq,nz⟩ := leading_derivative P d
  have E : ∃ r, table P m r i ≠ 0 := by
    by_contra! h0
    apply nz
    apply PowerSeries.ext
    intro n
    rw [map_zero]
    exact h0 n
  obtain ⟨r,nr⟩ := E
  have le : r ≤ h := le_of_not_gt fun bad => nr (deriv_short l i m r bad)
  obtain ⟨s,j,se,sl,su,hj,jq,H⟩ := detected a hs norm g one hi (table P m) le ⟨i,nr⟩
  refine ⟨s,j,se,sl,su,hj,jq,⟨m,eq,?_⟩,?_⟩
  · rw [taylor_coeff _ _ _ eq.le,linear_series a l]
    exact (H _ _ (l m)).1
  · intro u hu
    rw [taylor_coeff _ _ _ (by omega),linear_vanish _ _ _ hu,add_zero]
    exact (H _ _ (l u)).2
end I6B
