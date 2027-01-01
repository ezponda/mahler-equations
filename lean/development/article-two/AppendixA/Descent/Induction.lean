/-
Modified copy of `MahlerII/Mult/Descent.lean` and of the structure `DescentData` of
`MahlerII/Assumptions.lean` (Lean-II-R6, round 096; clean copy of round 101).
Change (run 163): the field `Var` lives in an arbitrary universe `u` instead of `Type`,
so that the descent applies to fields in any universe; namespace `A163`.
Proofs unchanged. Numbering in the comments is that of Lean-II-R6 (A.3 cut, A.5 separation).
-/
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace A163

universe u

/-- Hypothesis structure: conclusions of Lemmas A.2, A.3, A.5 (and the ambient case of A.3)
for one fixed test polynomial `P` with `ν(P) = nuP`, in the form used by the descent.
Constants: `n = t+1`, `L = qΔⁿ`, `Kstar = K*`, `C0 = C₀`, `D` the degree bound (mult.tex 42–46). -/
structure DescentData (n D L Kstar C0 : ℕ) : Type (u + 1) where
  /-- irreducible closed subsets of `𝔸ⁿ_C` met by the descent -/
  Var : Type u
  codim : Var → ℕ
  deg : Var → ℕ
  /-- `μ(V) = min_{Q ∈ I(V)} ord_x Q(x, y(x))` (mult.tex 70–74) -/
  mu : Var → ℕ
  /-- `ν(P) = ord_x P(x, y(x))` for the fixed nonzero test polynomial `P` of degree `≤ D` -/
  nuP : ℕ
  deg_pos : ∀ V, 1 ≤ deg V
  codim_le : ∀ V, codim V ≤ n
  /-- ambient case of Lemma A.3 (mult.tex 186–188, 398–400): a hypersurface of degree `≤ D`
  and contact `≥ ν(P)/D` -/
  start : 0 < nuP → ∃ V, codim V = 1 ∧ deg V ≤ D ∧ nuP ≤ D * mu V
  /-- dominance over the parameter (mult.tex 75–78, 404): `μ(V) > 1` forces `codim V < n` -/
  codim_lt : ∀ V, 1 < mu V → codim V < n
  /-- one step of the descent (Lemmas A.2, A.5, A.3; mult.tex 404–427), `T_r = C0^(2r)` -/
  step : ∀ V, 1 < mu V →
    (∃ V', codim V' = codim V + 1 ∧ deg V' ≤ L * deg V * C0 ^ (2 * codim V) ∧
        mu V ≤ n * (L * deg V * C0 ^ (2 * codim V)) * mu V') ∨
    (∃ E, codim E < codim V ∧
        deg E * C0 ^ (2 * codim V * (codim V - codim E)) ≤ Kstar * deg V ∧ mu V ≤ mu E)


section Descent

variable {n D L Kstar C0 : ℕ}

/-- Exponent identity used for the enlargement branch (mult.tex 420–424):
`r² - s² - 2 r f = -f²` with `r = s + f`. -/
lemma enlarge_exp (s f : ℕ) : 2 * s ^ 2 + 2 * (s + f) * f * 2 = 2 * (s + f) ^ 2 + 2 * f ^ 2 := by
  ring

/-- `H² C0^j ≤ C0^(2 r²)` implies `H ≤ C0^(r²)`. -/
lemma deg_le_B {H j r : ℕ} (hC : 1 ≤ C0) (h : H ^ 2 * C0 ^ j ≤ C0 ^ (2 * r ^ 2)) :
    H ≤ C0 ^ (r ^ 2) := by
  have h1 : H ^ 2 ≤ (C0 ^ (r ^ 2)) ^ 2 := by
    calc H ^ 2 ≤ H ^ 2 * C0 ^ j := Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega))
      _ ≤ C0 ^ (2 * r ^ 2) := h
      _ = (C0 ^ (r ^ 2)) ^ 2 := by rw [← pow_mul]; ring_nf
  exact (Nat.pow_le_pow_iff_left (by norm_num)).1 h1

/-- The ratio invariant bounds the number of steps: `j ≤ 2 n²`. -/
lemma steps_le {H j r : ℕ} (hC : 2 ≤ C0) (hH : 1 ≤ H) (hr : r ≤ n)
    (h : H ^ 2 * C0 ^ j ≤ C0 ^ (2 * r ^ 2)) : j ≤ 2 * n ^ 2 := by
  have h1 : C0 ^ j ≤ C0 ^ (2 * n ^ 2) := by
    calc C0 ^ j ≤ H ^ 2 * C0 ^ j := Nat.le_mul_of_pos_left _ (by positivity)
      _ ≤ C0 ^ (2 * r ^ 2) := h
      _ ≤ C0 ^ (2 * n ^ 2) := Nat.pow_le_pow_right (by omega)
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hr 2))
  exact (Nat.pow_le_pow_iff_right (by omega)).1 h1

/-- One step of the descent preserves both invariants with `j ↦ j + 1`
(mult.tex 404–431). -/
lemma descent_step (S : DescentData n D L Kstar C0) (hL : L ^ 2 ≤ C0) (hK : Kstar ^ 2 ≤ C0)
    (hC : 2 ≤ C0) (V : S.Var) (j : ℕ) (hμ : 1 < S.mu V)
    (hinv : S.deg V ^ 2 * C0 ^ j ≤ C0 ^ (2 * S.codim V ^ 2))
    (hcon : S.nuP ≤ D * (n * C0 ^ (n ^ 2)) ^ j * S.mu V) :
    ∃ V' : S.Var, S.deg V' ^ 2 * C0 ^ (j + 1) ≤ C0 ^ (2 * S.codim V' ^ 2) ∧
      S.nuP ≤ D * (n * C0 ^ (n ^ 2)) ^ (j + 1) * S.mu V' := by
  have hC1 : 1 ≤ C0 := by omega
  set r := S.codim V with hr
  set H := S.deg V with hHdef
  have hrn : r < n := S.codim_lt V hμ
  have hHB : H ≤ C0 ^ (r ^ 2) := deg_le_B hC1 hinv
  rcases S.step V hμ with ⟨V', hc', hd', hm'⟩ | ⟨E, hcE, hdE, hmE⟩
  · refine ⟨V', ?_, ?_⟩
    · rw [hc']
      calc S.deg V' ^ 2 * C0 ^ (j + 1)
          ≤ (L * H * C0 ^ (2 * r)) ^ 2 * C0 ^ (j + 1) :=
            Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hd' 2)
        _ = (L ^ 2 * C0) * C0 ^ (4 * r) * (H ^ 2 * C0 ^ j) := by ring
        _ ≤ (C0 * C0) * C0 ^ (4 * r) * C0 ^ (2 * r ^ 2) := by
            gcongr
        _ = C0 ^ (2 * (r + 1) ^ 2) := by ring
    · have hLHT : L * H * C0 ^ (2 * r) ≤ C0 ^ (n ^ 2) :=
        calc L * H * C0 ^ (2 * r) ≤ C0 * C0 ^ (r ^ 2) * C0 ^ (2 * r) := by
              gcongr
              calc L ≤ L ^ 2 := Nat.le_self_pow (by norm_num) L
                _ ≤ C0 := hL
          _ = C0 ^ ((r + 1) ^ 2) := by ring
          _ ≤ C0 ^ (n ^ 2) := Nat.pow_le_pow_right (by omega) (Nat.pow_le_pow_left hrn 2)
      calc S.nuP ≤ D * (n * C0 ^ (n ^ 2)) ^ j * S.mu V := hcon
        _ ≤ D * (n * C0 ^ (n ^ 2)) ^ j * (n * (L * H * C0 ^ (2 * r)) * S.mu V') := by
            gcongr
        _ ≤ D * (n * C0 ^ (n ^ 2)) ^ j * (n * C0 ^ (n ^ 2) * S.mu V') := by gcongr
        _ = D * (n * C0 ^ (n ^ 2)) ^ (j + 1) * S.mu V' := by ring
  · obtain ⟨f, hf⟩ : ∃ f, r = S.codim E + (f + 1) := ⟨r - S.codim E - 1, by omega⟩
    set s := S.codim E with hs
    have hsub : r - s = f + 1 := by omega
    rw [hsub] at hdE
    refine ⟨E, ?_, ?_⟩
    · -- cancel `C0 ^ (4 r (f+1))`
      have key : S.deg E ^ 2 * C0 ^ (j + 1) * C0 ^ (2 * r * (f + 1) * 2)
          ≤ C0 ^ (2 * s ^ 2) * C0 ^ (2 * r * (f + 1) * 2) := by
        calc S.deg E ^ 2 * C0 ^ (j + 1) * C0 ^ (2 * r * (f + 1) * 2)
            = (S.deg E * C0 ^ (2 * r * (f + 1))) ^ 2 * C0 * C0 ^ j := by ring
          _ ≤ (Kstar * H) ^ 2 * C0 * C0 ^ j := by gcongr
          _ = Kstar ^ 2 * C0 * (H ^ 2 * C0 ^ j) := by ring
          _ ≤ C0 * C0 * C0 ^ (2 * r ^ 2) := by gcongr
          _ = C0 ^ (2 * r ^ 2 + 2) := by ring
          _ ≤ C0 ^ (2 * r ^ 2 + 2 * (f + 1) ^ 2) := Nat.pow_le_pow_right (by omega)
              (by nlinarith)
          _ = C0 ^ (2 * s ^ 2) * C0 ^ (2 * r * (f + 1) * 2) := by
              rw [← pow_add]; congr 1; rw [hf]; ring
      exact Nat.le_of_mul_le_mul_right key (by positivity)
    · have h1 : 1 ≤ n * C0 ^ (n ^ 2) := Nat.one_le_iff_ne_zero.2
        (Nat.mul_ne_zero (by omega) (by positivity))
      calc S.nuP ≤ D * (n * C0 ^ (n ^ 2)) ^ j * S.mu V := hcon
        _ ≤ D * (n * C0 ^ (n ^ 2)) ^ (j + 1) * S.mu E := by
            gcongr <;> first | omega | exact h1

/-- The descent (mult.tex 397–440), abstract form: `ν(P) ≤ D (n B_n)^{2n²}`, `B_n = C0^{n²}`.
Proved modulo `DescentData` (Lemmas A.2, A.3, A.5). -/
theorem descent_bound (S : DescentData n D L Kstar C0) (hn : 1 ≤ n) (hD : 1 ≤ D)
    (hL1 : 1 ≤ L) (hK1 : 1 ≤ Kstar) (hC0 : C0 = D * L ^ 2 * Kstar ^ 2) (hC : 2 ≤ C0) :
    S.nuP ≤ D * (n * C0 ^ (n ^ 2)) ^ (2 * n ^ 2) := by
  have hL : L ^ 2 ≤ C0 := by
    rw [hC0]; calc L ^ 2 = 1 * L ^ 2 * 1 := by ring
      _ ≤ D * L ^ 2 * Kstar ^ 2 := by gcongr; exact Nat.one_le_pow _ _ hK1
  have hK : Kstar ^ 2 ≤ C0 := by
    rw [hC0]; calc Kstar ^ 2 = 1 * 1 * Kstar ^ 2 := by ring
      _ ≤ D * L ^ 2 * Kstar ^ 2 := by gcongr; exact Nat.one_le_pow _ _ hL1
  have hDC : D ≤ C0 := by
    rw [hC0]; calc D = D * 1 * 1 := by ring
      _ ≤ D * L ^ 2 * Kstar ^ 2 := by
          gcongr <;> exact Nat.one_le_pow _ _ (by assumption)
  have hnB : 1 ≤ n * C0 ^ (n ^ 2) := Nat.one_le_iff_ne_zero.2
    (Nat.mul_ne_zero (by omega) (by positivity))
  -- main induction on the remaining number of admissible steps
  have main : ∀ m : ℕ, ∀ (V : S.Var) (j : ℕ), 2 * n ^ 2 - j ≤ m →
      S.deg V ^ 2 * C0 ^ j ≤ C0 ^ (2 * S.codim V ^ 2) →
      S.nuP ≤ D * (n * C0 ^ (n ^ 2)) ^ j * S.mu V →
      S.nuP ≤ D * (n * C0 ^ (n ^ 2)) ^ (2 * n ^ 2) := by
    intro m
    induction m with
    | zero =>
      intro V j hm hinv hcon
      have hj := steps_le hC (S.deg_pos V) (S.codim_le V) hinv
      by_cases hμ : 1 < S.mu V
      · obtain ⟨V', hinv', -⟩ := descent_step S hL hK hC V j hμ hinv hcon
        have := steps_le hC (S.deg_pos V') (S.codim_le V') hinv'
        omega
      · calc S.nuP ≤ D * (n * C0 ^ (n ^ 2)) ^ j * S.mu V := hcon
          _ ≤ D * (n * C0 ^ (n ^ 2)) ^ (2 * n ^ 2) * 1 := by
              gcongr <;> first | omega | exact hnB
          _ = _ := by ring
    | succ m ih =>
      intro V j hm hinv hcon
      have hj := steps_le hC (S.deg_pos V) (S.codim_le V) hinv
      by_cases hμ : 1 < S.mu V
      · obtain ⟨V', hinv', hcon'⟩ := descent_step S hL hK hC V j hμ hinv hcon
        exact ih V' (j + 1) (by omega) hinv' hcon'
      · calc S.nuP ≤ D * (n * C0 ^ (n ^ 2)) ^ j * S.mu V := hcon
          _ ≤ D * (n * C0 ^ (n ^ 2)) ^ (2 * n ^ 2) * 1 := by
              gcongr <;> first | omega | exact hnB
          _ = _ := by ring
  rcases Nat.eq_zero_or_pos S.nuP with h0 | hpos
  · rw [h0]; exact Nat.zero_le _
  obtain ⟨V0, hc0, hd0, hm0⟩ := S.start hpos
  refine main (2 * n ^ 2) V0 0 (by omega) ?_ ?_
  · rw [hc0]
    calc S.deg V0 ^ 2 * C0 ^ 0 ≤ D ^ 2 * 1 := by simp only [pow_zero]; gcongr
      _ ≤ C0 ^ 2 := by simpa using Nat.pow_le_pow_left hDC 2
      _ = C0 ^ (2 * 1 ^ 2) := by ring
  · simpa using hm0

end Descent

/-! ## The explicit constants of Theorem A.1 (mult.tex 42–46) -/

/-- `c = 8 n²` -/
def cst (n : ℕ) : ℕ := 8 * n ^ 2
/-- `L = q Δⁿ` -/
def Lc (n q Δ : ℕ) : ℕ := q * Δ ^ n
/-- `K* = 2 n! c^{n(n+1)}` -/
def Kst (n : ℕ) : ℕ := 2 * n.factorial * cst n ^ (n * (n + 1))
/-- `C₀ = D L² K*²` -/
def C0c (n q Δ D : ℕ) : ℕ := D * Lc n q Δ ^ 2 * Kst n ^ 2

lemma Kst_pos (n : ℕ) (hn : 1 ≤ n) : 1 ≤ Kst n := by
  unfold Kst cst
  have : 0 < n.factorial := Nat.factorial_pos n
  have : 0 < 8 * n ^ 2 := by positivity
  have : 0 < (8 * n ^ 2) ^ (n * (n + 1)) := by positivity
  nlinarith

/-- `C₀` is an integer multiple of `c^{n+1}`, so every `T_r = C₀^{2r}`, `r ≥ 1`, is admissible
in Lemma A.5 (mult.tex 407). -/
lemma cst_pow_dvd_C0 (n q Δ D : ℕ) (hn : 1 ≤ n) : cst n ^ (n + 1) ∣ C0c n q Δ D := by
  have h1 : cst n ^ (n + 1) ∣ cst n ^ (n * (n + 1)) := pow_dvd_pow _ (by nlinarith)
  have h2 : cst n ^ (n * (n + 1)) ∣ Kst n := Dvd.intro_left (2 * n.factorial) (by unfold Kst; ring)
  have h3 : Kst n ∣ Kst n ^ 2 := dvd_pow_self _ two_ne_zero
  unfold C0c
  exact (h1.trans (h2.trans h3)).mul_left _

/-- **Theorem A.1, inequality (`mult:explicit`)**, proved modulo `DescentData`:
`ord_x P(x, y(x)) ≤ D (n B_n)^{2n²}` with `n = t+1`, `B_n = C₀^{n²}`. -/
theorem thmA1_explicit (t q Δ D : ℕ) (ht : 1 ≤ t) (hq : 2 ≤ q) (hΔ : 2 ≤ Δ) (hD : 2 ≤ D)
    (S : DescentData (t + 1) D (Lc (t + 1) q Δ) (Kst (t + 1)) (C0c (t + 1) q Δ D)) :
    S.nuP ≤ D * ((t + 1) * C0c (t + 1) q Δ D ^ ((t + 1) ^ 2)) ^ (2 * (t + 1) ^ 2) := by
  have hL : 1 ≤ Lc (t + 1) q Δ := by unfold Lc; have := Nat.one_le_pow (t+1) Δ (by omega); nlinarith
  have hK := Kst_pos (t + 1) (by omega)
  refine descent_bound S (by omega) (by omega) hL hK rfl ?_
  unfold C0c
  have : 1 ≤ Lc (t + 1) q Δ ^ 2 := Nat.one_le_pow _ _ hL
  have : 1 ≤ Kst (t + 1) ^ 2 := Nat.one_le_pow _ _ hK
  calc 2 ≤ D * 1 * 1 := by omega
    _ ≤ _ := by gcongr

end A163
