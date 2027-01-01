import CandidateII.Mixed.Values
import CandidateII.Mixed.Rows

/-!
# Return to the given lists: the independence assertion (Theorem `mixed:weights`, (ii))

Abstract form, for any family `v` of further values (the observations of the
variable blocks in the application). If the chain values `U_j(α^n)`, `j < r`,
`q ∤ n`, together with `v`, are algebraically independent, and the symbols
`T_0, …, T_{r-1}` are distinct, then the values `W_i(α^n)`, `i < r`, `q ∤ n`,
together with `v`, are algebraically independent (`independent_W`).

The proof is the one printed under "Return to the given lists": (mixed:back)
writes each `W_i(α^n)` as a finite row in the chain values (`ev_W_expand`),
the rows map to `(V_n Π_{h<j}(T_i - T_h))_{j ≤ i}` in the domain of formal
dilations, and the terminal column (`terminal_column`) gives full row rank.
No difference of symbols is inverted.
-/

set_option autoImplicit false

noncomputable section
namespace CandidateII.Mixed

open Finset

/-- Chain coordinates `(j, n)`: `j < r`, `n ≥ 1`, `q ∤ n`. -/
abbrev ChainIndex (q r : ℕ) := {x : ℕ × ℕ // x.1 < r ∧ 0 < x.2 ∧ ¬ q ∣ x.2}

/-- Labels of the constant side of the independence assertion: `n ≥ 1`, `q ∤ n`. -/
abbrev Label (q : ℕ) := {n : ℕ // 0 < n ∧ ¬ q ∣ n}

theorem label_mul {q n d : ℕ} (hn : 0 < n ∧ ¬ q ∣ n) (hd : 0 < d ∧ Nat.Coprime d q) :
    0 < n * d ∧ ¬ q ∣ n * d :=
  ⟨Nat.mul_pos hn.1 hd.1, fun h => hn.2 (Nat.Coprime.dvd_of_dvd_mul_right hd.2.symm h)⟩

variable {K : Type*} [Field K] {Ω : Type*} [NormedField Ω] [Algebra K Ω]

variable (Ω) in
/-- The value `U_j(α^{q^H n})` of the chain coordinate `(j, n)` at level `H`. -/
def chainValue (q : ℕ) (T : ℕ → ℕ →₀ ℚ) (α : K) {r : ℕ} (H : ℕ) (x : ChainIndex q r) : Ω :=
  ev (U q T x.val.1 : ArithmeticFunction K) (algebraMap K Ω α ^ (q ^ H * x.val.2))

section Independence
variable {Y : Type*}

/-- The coordinate vector of `U_j(β^k)`; zero outside the chain coordinates. -/
def chainCoord (q r j k : ℕ) : (ChainIndex q r ⊕ Y) →₀ K :=
  if h : j < r ∧ 0 < k ∧ ¬ q ∣ k then Finsupp.single (Sum.inl ⟨(j, k), h⟩) 1 else 0

/-- The row of `W_i(β^n)` in the chain coordinates, from (mixed:back). -/
def wRow (q : ℕ) (T : ℕ → ℕ →₀ ℚ)
    (hT : ∀ j, ∀ d ∈ (T j).support, 0 < d ∧ Nat.Coprime d q) (r : ℕ)
    (x : Fin r × Label q) : (ChainIndex q r ⊕ Y) →₀ K :=
  ∑ j ∈ range (x.1.val + 1), ∑ d ∈ (letters_newton (K := K) T hT x.1.val j).1.toFinset,
    (newton T x.1.val j : ArithmeticFunction K) d • chainCoord q r j (x.2.val * d)

/-- The image of a row in the domain of formal dilations. -/
def wImage (T : ℕ → ℕ →₀ ℚ) {q r : ℕ} (x : Fin r × Label q) : ℕ → ArithmeticFunction K :=
  ∑ j ∈ range (x.1.val + 1), Pi.single j (dil x.2.val * newton T x.1.val j)

/-- Full row rank of the images, for distinct symbols. -/
theorem wImage_independent [CharZero K] {q r : ℕ} (T : ℕ → ℕ →₀ ℚ)
    (hpos : ∀ j, ∀ d ∈ (T j).support, d ≠ 0) (hinj : ∀ i < r, ∀ h < i, T i ≠ T h) :
    LinearIndependent K (wImage (K := K) T : Fin r × Label q → ℕ → ArithmeticFunction K) := by
  classical
  rw [linearIndependent_iff]
  intro g hg
  let G : ℕ → ArithmeticFunction K := fun i =>
    ∑ x ∈ g.support, if x.1.val = i then g x • dil x.2.val else 0
  have hcol : ∀ j < r, ∑ i ∈ Ico j r, G i * newton T i j = 0 := by
    intro j _
    have h1 := congrFun hg j
    rw [Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_apply] at h1
    simp only [Pi.smul_apply, wImage, Finset.sum_apply, Finset.sum_pi_single, Pi.zero_apply] at h1
    refine Eq.trans ?_ h1
    simp only [G, Finset.sum_mul, ite_mul, zero_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [Finset.sum_ite_eq]
    have hiff : x.1.val ∈ Ico j r ↔ j ∈ range (x.1.val + 1) := by
      rw [Finset.mem_Ico, Finset.mem_range]
      have := x.1.isLt
      omega
    by_cases hx : j ∈ range (x.1.val + 1)
    · rw [ite_eq_left (hiff.mpr hx), ite_eq_left hx, smul_mul_assoc]
    · rw [ite_eq_right (fun h => hx (hiff.mp h)), ite_eq_right hx, smul_zero]
  have hG := terminal_column G (newton T)
    (fun i hi => newton_diag_ne_zero T hpos (fun h hh => hinj i hi h hh)) hcol
  have key : ∀ i n, n ≠ 0 →
      G i n = ∑ x ∈ g.support, if x.1.val = i ∧ n = x.2.val then g x else 0 := by
    intro i n hn
    simp only [G, finset_sum_apply]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    by_cases h1 : x.1.val = i
    · rw [ite_eq_left h1, ArithmeticFunction.smul_map, dil_apply, ite_eq_right hn, smul_eq_mul]
      by_cases h2 : n = x.2.val
      · rw [ite_eq_left h2, mul_one, ite_eq_left ⟨h1, h2⟩]
      · rw [ite_eq_right h2, mul_zero, ite_eq_right (fun h => h2 h.2)]
    · rw [ite_eq_right h1, ArithmeticFunction.zero_apply, ite_eq_right (fun h => h1 h.1)]
  refine Finsupp.ext (fun x => ?_)
  have hx := congrArg (fun f : ArithmeticFunction K => f x.2.val) (hG x.1.val x.1.isLt)
  simp only [ArithmeticFunction.zero_apply] at hx
  rw [key _ _ x.2.2.1.ne'] at hx
  rw [Finset.sum_eq_single x] at hx
  · rw [ite_eq_left ⟨rfl, rfl⟩] at hx
    rw [hx, Finsupp.coe_zero, Pi.zero_apply]
  · intro b _ hb
    exact ite_eq_right (fun h => hb (Prod.ext (Fin.ext h.1) (Subtype.ext h.2.symm)))
  · intro hx'
    rw [Finsupp.notMem_support_iff.mp hx']
    exact ite_self 0

/-- Return to the given lists. -/
theorem independent_W [CompleteSpace Ω] [CharZero K] {q r : ℕ} (hq : 2 ≤ q) (T : ℕ → ℕ →₀ ℚ)
    (hT : ∀ j, ∀ d ∈ (T j).support, 0 < d ∧ Nat.Coprime d q)
    (hinj : ∀ i < r, ∀ h < i, T i ≠ T h)
    {α : K} (hα : ‖algebraMap K Ω α‖ < 1) (v : Y → Ω)
    (hind : AlgebraicIndependent K (Sum.elim (chainValue Ω q T α 0 : ChainIndex q r → Ω) v)) :
    AlgebraicIndependent K (Sum.elim (fun x : Fin r × Label q =>
        ev (W q (T x.1.val) : ArithmeticFunction K) (algebraMap K Ω α ^ x.2.val)) v) := by
  classical
  let X : ChainIndex q r ⊕ Y → Ω := Sum.elim (chainValue Ω q T α 0) v
  let ρ : (Fin r × Label q) ⊕ Y → (ChainIndex q r ⊕ Y →₀ K) :=
    Sum.elim (wRow q T hT r) (fun y => Finsupp.single (Sum.inr y) 1)
  let Ψ : (ChainIndex q r ⊕ Y →₀ K) →ₗ[K] ((ℕ → ArithmeticFunction K) × (Y →₀ K)) :=
    Finsupp.linearCombination K (Sum.elim
      (fun c : ChainIndex q r =>
        ((Pi.single c.val.1 (dil c.val.2) : ℕ → ArithmeticFunction K), (0 : Y →₀ K)))
      (fun y => ((0 : ℕ → ArithmeticFunction K), Finsupp.single y (1 : K))))
  have hcoord : ∀ j k, j < r → 0 < k → ¬ q ∣ k →
      Ψ (chainCoord q r j k) = (LinearMap.inl K (ℕ → ArithmeticFunction K) (Y →₀ K) ∘ₗ
        LinearMap.single K (fun _ : ℕ => ArithmeticFunction K) j) (dil k) := by
    intro j k hj hk hqk
    rw [chainCoord, dite_eq_left ⟨hj, hk, hqk⟩, Finsupp.linearCombination_single, one_smul]
    rfl
  have hrow : ∀ x : Fin r × Label q,
      Ψ (wRow q T hT r x) = LinearMap.inl K (ℕ → ArithmeticFunction K) (Y →₀ K) (wImage T x) := by
    intro x
    simp only [wRow, wImage, map_sum, map_smul]
    refine Finset.sum_congr rfl (fun j hj => ?_)
    have hjr : j < r := by
      have := Finset.mem_range.mp hj
      have := x.1.isLt
      omega
    change _ = (LinearMap.inl K (ℕ → ArithmeticFunction K) (Y →₀ K) ∘ₗ
        LinearMap.single K (fun _ : ℕ => ArithmeticFunction K) j)
          (dil x.2.val * newton T x.1.val j)
    rw [dil_mul_sum (letters_newton (K := K) T hT x.1.val j).suppIn, map_sum]
    refine Finset.sum_congr rfl (fun d hd => ?_)
    have hl := label_mul x.2.2 ((letters_newton (K := K) T hT x.1.val j).mem hd)
    rw [map_smul, hcoord j _ hjr hl.1 hl.2]
  have hcomp : Ψ ∘ ρ = Sum.elim (LinearMap.inl K (ℕ → ArithmeticFunction K) (Y →₀ K) ∘ wImage T)
      (LinearMap.inr K (ℕ → ArithmeticFunction K) (Y →₀ K) ∘ fun y => Finsupp.single y (1 : K)) := by
    funext x
    rcases x with x | y
    · exact hrow x
    · simp only [Function.comp_apply, Sum.elim_inr, ρ, Ψ, Finsupp.linearCombination_single,
        one_smul, LinearMap.inr_apply]
  have hlin : LinearIndependent K ρ := by
    apply LinearIndependent.of_comp Ψ
    rw [hcomp]
    exact linearIndependent_inl_union_inr' (wImage_independent T (fun j d hd => (hT j d hd).1.ne')
      hinj) (by simpa [Finsupp.coe_basisSingleOne] using
        (Finsupp.basisSingleOne (R := K) (ι := Y)).linearIndependent)
  refine algebraicIndependent_of_rows hind ρ hlin _ ?_
  rintro (⟨i, n⟩ | y)
  · simp only [Sum.elim_inl, ρ, wRow, map_sum, map_smul]
    rw [ev_W_expand hq T hT i.val hα n.2.1.ne']
    refine Finset.sum_congr rfl (fun j hj => Finset.sum_congr rfl (fun d hd => ?_))
    have hjr : j < r := by
      have := Finset.mem_range.mp hj
      have := i.isLt
      omega
    have hl := label_mul n.2 ((letters_newton (K := K) T hT i.val j).mem hd)
    rw [chainCoord, dite_eq_left ⟨hjr, hl⟩, Finsupp.linearCombination_single, one_smul,
      Algebra.smul_def]
    simp [chainValue]
  · simp [ρ, Finsupp.linearCombination_single]

end Independence

end CandidateII.Mixed
