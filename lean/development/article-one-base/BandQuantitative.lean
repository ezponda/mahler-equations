import BandFiniteDerivations

/-! Quantitative differential induction with a degree budget before the
coefficient choice. -/
namespace ArticleI.Manuscript
open Finset MvPolynomial
open scoped Classical

/-- The factor-bound and finite derivation estimates imply quantitative
nonvanishing for all finite separated sums of Laurent characters. -/
theorem bandQuantitativeNonvanishing {S F I : Type} [Fintype S] [Field F] [Algebra K F]
    (x : S → Fˣ) (b : I → S → ℤ) (C : ℝ) (positive : 0 < C)
    (control : ∀ (H : ℕ) (u : S → ℤ),
      BandRationalDegree (fun p => (x p : F)) H ((∏ p, x p ^ u p : Fˣ) : F) →
        ∀ p : S, |(u p : ℝ)| ≤ C * H)
    {r G : ℕ} (D : Fin r → Derivation K F F)
    (detect : ∀ y : F, (∀ a : K, y ≠ algebraMap K F a) → ∃ j, D j y ≠ 0)
    (deriv : ∀ j H y, BandRationalDegree (fun p => (x p : F)) H y →
        BandRationalDegree (fun p => (x p : F)) (2*H+G) (D j y))
    (logder : ∀ j (u : S → ℤ), BandRationalDegree (fun p => (x p : F)) G
        (D j (↑(∏ p, x p ^ u p : Fˣ) : F) / (↑(∏ p, x p ^ u p : Fˣ) : F))) :
    ∀ (t : Finset I) (H : ℕ) (c : I → F), t.Nonempty →
      (∀ i ∈ t, c i ≠ 0 ∧ BandRationalDegree (fun p => (x p : F)) H (c i)) →
      (∀ i ∈ t, ∀ j ∈ t, i ≠ j →
        2*C*((6^t.card*(H+2*G+1) : ℕ) : ℝ) < ‖fun p : S => ((b i p - b j p : ℤ) : ℝ)‖) →
      (∑ i ∈ t, c i * ((∏ p, x p ^ b i p : Fˣ) : F)) ≠ 0 := by
  classical
  let M := 2*G
  let χ (u : S → ℤ) : F := ((∏ p, x p ^ u p : Fˣ) : F)
  have unit (u : S → ℤ) : χ u ≠ 0 := Units.ne_zero _
  have ratio (u v : S → ℤ) : χ (u-v) = χ u/χ v := by
    simp only [χ,Pi.sub_apply,Units.coe_prod,Units.val_zpow_eq_zpow_val,← prod_div_distrib]
    exact prod_congr rfl fun p _ => zpow_sub₀ (x p).ne_zero _ _
  intro t
  induction t using Finset.strongInductionOn with
  | _ t ih =>
    intro H c occupied coeffs gap relation
    obtain ⟨i,hi⟩ := occupied
    by_cases single : t = {i}
    · change ∑ j ∈ t, c j * χ (b j) = 0 at relation
      rw [single,sum_singleton] at relation
      exact mul_ne_zero (coeffs i hi).1 (unit _) relation
    have ex : ∃ j ∈ t, j ≠ i := by
      by_contra no
      push Not at no
      apply single
      ext j
      exact ⟨fun hj => mem_singleton.mpr (no j hj),fun e => (mem_singleton.mp e).symm ▸ hi⟩
    obtain ⟨j,hj,hji⟩ := ex
    let a (l : I) := c l/c i
    let u (l : I) := χ (b l-b i)
    have aDeg (l : I) (hl : l ∈ t) : BandRationalDegree (fun p => (x p : F)) (2*H) (a l) := by
      simpa [a,two_mul] using bandDegree_div (coeffs l hl).2 (coeffs i hi).2 (coeffs i hi).1
    have aNZ : a j ≠ 0 := div_ne_zero (coeffs j hj).1 (coeffs i hi).1
    have uNZ (l : I) : u l ≠ 0 := unit _
    have bound : H ≤ 6^t.card*(H+M+1) := by
      have power : 1 ≤ (6 : ℕ)^t.card := Nat.one_le_pow _ _ (by decide)
      exact (by omega : H ≤ H+M+1).trans (by simpa using Nat.mul_le_mul_right (H+M+1) power)
    have far : ∃ p : S, C*(2*H : ℕ) < |((b j p-b i p : ℤ) : ℝ)| := by
      by_contra no
      push Not at no
      have hb : C*(2*H : ℕ) ≤ 2*C*((6^t.card*(H+M+1) : ℕ) : ℝ) := by
        calc
          _ = 2*C*(H:ℝ) := by push_cast; ring
          _ ≤ _ := mul_le_mul_of_nonneg_left (by exact_mod_cast bound) (by positivity)
      have hn : ‖fun p : S => ((b j p - b i p : ℤ) : ℝ)‖ ≤ C*(2*H : ℕ) := by
        apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
        intro p
        simpa [Real.norm_eq_abs] using no p
      exact (gap j hj i hi hji).not_ge (hn.trans hb)
    obtain ⟨p,hp⟩ := far
    obtain ⟨d,hd⟩ := detect (a j*u j)
      (bandLargeCharacterNonconstant x C control (2*H) (b j-b i) p hp aNZ (aDeg j hj))
    let c' (l : I) := D d (a l) + a l * (D d (u l)/u l)
    have c'Deg (l : I) (hl : l ∈ t) :
        BandRationalDegree (fun p => (x p : F)) (6*H+M) (c' l) := by
      have v := deriv d (2*H) (a l) (aDeg l hl)
      have w := bandDegree_mul (aDeg l hl) (logder d (b l-b i))
      have ww := bandDegree_add v w
      exact (show 2*(2*H)+G+(2*H+G) = 6*H+M by dsimp [M]; omega) ▸ ww
    have derivative (l : I) : D d (a l * u l) = c' l * u l := by
      rw [(D d).leibniz,smul_eq_mul,smul_eq_mul]
      dsimp [c']
      rw [add_mul,mul_assoc,mul_comm (u l),div_mul_cancel₀ _ (uNZ l),add_comm]
    have cj : c' j ≠ 0 := by intro z; exact hd (by rw [derivative,z,zero_mul])
    have ci : c' i = 0 := by simp [c',a,u,χ,(coeffs i hi).1]
    have scale (l : I) : a l * u l = (c l*χ (b l))/(c i*χ (b i)) := by
      rw [show u l = χ (b l-b i) from rfl,ratio]
      exact div_mul_div_comm _ _ _ _
    have normalized : ∑ l ∈ t, a l * u l = 0 := by
      simp_rw [scale]
      rw [← sum_div,relation,zero_div]
    have dh := congrArg (D d) normalized
    simp only [map_sum,map_zero,derivative] at dh
    have zero : ∑ l ∈ t, c' l * χ (b l) = 0 := by
      simp_rw [u,ratio,← mul_div_assoc,← sum_div] at dh
      exact (div_eq_zero_iff.mp dh).resolve_right (unit _)
    let s := t.filter (fun l => c' l ≠ 0)
    have subset : s ⊆ t := filter_subset _ _
    have sub : s ⊂ t := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨subset,?_⟩
      intro eq
      have hh : i ∈ s := by rw [eq]; exact hi
      exact (mem_filter.mp hh).2 ci
    have srelation : ∑ l ∈ s, c' l * χ (b l) = 0 := by
      rw [← zero]
      apply sum_subset subset
      intro l hl outside
      have z : c' l = 0 := by simpa [s,hl] using outside
      simp [z]
    apply ih s sub (6*H+M) c' ⟨j,mem_filter.mpr ⟨hj,cj⟩⟩
      (fun l hl => ⟨(mem_filter.mp hl).2,c'Deg l (subset hl)⟩) _ srelation
    intro l hl m hm ne
    have power : (6 : ℕ)^(s.card+1) ≤ 6^t.card := Nat.pow_le_pow_right (by decide) (Nat.succ_le_of_lt (card_lt_card sub))
    have smaller : 6^s.card*((6*H+M)+M+1) ≤ 6^t.card*(H+M+1) := by
      calc
        _ ≤ 6^s.card*(6*(H+M+1)) := Nat.mul_le_mul_left _ (by omega)
        _ = 6^(s.card+1)*(H+M+1) := by rw [pow_succ,mul_assoc]
        _ ≤ _ := Nat.mul_le_mul_right _ power
    exact (mul_le_mul_of_nonneg_left (by exact_mod_cast smaller) (by positivity)).trans_lt
      (gap l (subset hl) m (subset hm) ne)

end ArticleI.Manuscript
