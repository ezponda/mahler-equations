import BandSetup
import BandGradeIsolation
import BandQuotient

/-! Passage from the clustered remainder to the separated-monomial lemma. -/
namespace ArticleI.Manuscript
open Finset Filter MvPolynomial
open scoped Classical Topology

private theorem bandExponentDistance (S : Alphabet) (a b : S →₀ ℕ) {T : ℝ} (pos : 0 < T) :
    exponentDistance (fun p => (a p : ℤ)) (fun p => (b p : ℤ)) =
      T * dist (fun p : S => (a p : ℝ)/T) (fun p : S => (b p : ℝ)/T) := by
  rw [exponentDistance,dist_eq_norm]
  have eq : (fun p : S => (((a p : ℤ) - (b p : ℤ) : ℤ) : ℝ)) =
      T • ((fun p : S => (a p : ℝ)/T) - (fun p : S => (b p : ℝ)/T)) := by
    funext p
    simp only [Int.cast_sub,Int.cast_natCast,Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
    field_simp
  rw [eq,norm_smul,Real.norm_eq_abs,abs_of_pos pos]

/-- The nonbinomial factor cannot divide a clustered remainder with
coprime bounded numerator, given the separated-monomial lemma.
The numerator is the term at the origin, even for empty groups. -/
theorem nonbinomialBandContradiction {J : Type} [Fintype J]
    (separation : SeparatedMonomials) (S : Alphabet)
    (P D : MvPolynomial S K) (irr : Irreducible P) (regular : constantCoeff P ≠ 0)
    (terms : 3 ≤ P.support.card) (divD : P ∣ D)
    (T : ℕ → ℝ) (large : Tendsto T atTop atTop) (v : J → S → ℝ)
    (distinct : Function.Injective v) (offOrigin : ∀ j, v j ≠ 0)
    (A : ℕ → MvPolynomial S K) (H : ℕ) (height : ∀ n, (A n).totalDegree ≤ H)
    (survives : ∀ n, ¬ P ∣ A n)
    (cluster : ∀ ε > (0:ℝ), ∀ᶠ n in atTop,
      ∃ (U : MvPolynomial S K) (E : J → MvPolynomial S K),
        A n = D*U + ∑ j, E j ∧ ∀ j a, a ∈ (E j).support →
           dist (fun p : S => (a p : ℝ)/T n) (v j) < ε) : False := by
  classical
  let r (n : ℕ) : ℝ := 1/((n:ℝ)+1)
  let Accept (m n : ℕ) (pair : MvPolynomial S K × (J → MvPolynomial S K)) :=
    A n = D*pair.1 + ∑ j, pair.2 j ∧ ∀ j a, a ∈ (pair.2 j).support →
      dist (fun p : S => (a p : ℝ)/T n) (v j) < r m
  have data (m : ℕ) : ∀ᶠ n in atTop, ∃ p, Accept m n p :=
    (cluster (r m) (by unfold r; positivity)).mono fun n ⟨U,E,hU,hE⟩ => ⟨(U,E),hU,hE⟩
  obtain ⟨φ,W,mono,valid⟩ := diagonalBandWitnesses Accept data
  let E (n : ℕ) := (W n).2
  let active (n : ℕ) := (univ : Finset J).filter (fun j => ¬ P ∣ E n j)
  have tends : Tendsto (T ∘ φ) atTop atTop := large.comp mono.tendsto_atTop
  have radius : Tendsto r atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_mono
      (fun _ => le_add_of_nonneg_right (show (0:ℝ) ≤ 1 by norm_num))
      (tendsto_natCast_atTop_atTop (R := ℝ)))
  let loc : Option J → S → ℝ := fun i => i.elim 0 v
  have locInj : Function.Injective loc := by
    intro i j eq
    cases i <;> cases j
    · rfl
    · exact (offOrigin _ eq.symm).elim
    · exact (offOrigin _ eq).elim
    · exact congrArg some (distinct eq)
  obtain ⟨δ,hδ,distances⟩ := uniformDirectionTail (fun _ => loc) loc locInj
    (fun _ => tendsto_const_nhds)
  have gap (i j : Option J) (ne : i ≠ j) : δ < dist (loc i) (loc j) := by
    obtain ⟨n,hn⟩ := distances.exists
    exact hn i j ne
  have eliminate (s : Finset J) : ∀ᶠ n in atTop, active n ≠ s := by
    let I := Option ↥s
    let k := Fintype.card I
    have hk : 0 < k := Fintype.card_pos
    let enumerate : Fin k ≃ I := (Fintype.equivFin I).symm
    let f : I → Option J := Option.map Subtype.val
    have fInj : Function.Injective f := by
      intro i j eq
      cases i with
      | none => cases j <;> cases eq <;> rfl
      | some i =>
        cases j with
        | none => cases eq
        | some j =>
          exact congrArg some (Subtype.ext (Option.some.inj eq))
    obtain ⟨ε,T₀,hε,hT₀,nonzero⟩ :=
      separatedBandSumNotDvd separation S P irr regular terms k hk (δ/2) (by positivity)
    let C : ℝ := Fintype.card S + 1
    have Cp : 0 < C := by dsimp [C]; positivity
    let ρ := min (δ/4) (ε/(4*C))
    have hp : 0 < ρ := lt_min (by positivity) (by positivity)
    have cutoff := tends.eventually_ge_atTop (max T₀ (max ((H:ℝ)/ε) (2*C/ε)))
    filter_upwards [cutoff,radius.eventually_lt_const hp] with n big fine eqActive
    have scale : T₀ ≤ T (φ n) := (le_max_left _ _).trans big
    have Tpos := hT₀.trans_le scale
    have heightA : (H : ℝ) ≤ ε * T (φ n) := by
      have q : (H:ℝ)/ε ≤ T (φ n) := (le_max_left _ _).trans ((le_max_right _ _).trans big)
      simpa [mul_comm] using (div_le_iff₀ hε).mp q
    have cost : 2*C ≤ ε * T (φ n) := by
      have q : 2*C/ε ≤ T (φ n) := (le_max_right _ _).trans ((le_max_right _ _).trans big)
      simpa [mul_comm] using (div_le_iff₀ hε).mp q
    have activeDvd (j : s) : ¬ P ∣ E n j := by
      have yes : j.val ∈ active n := eqActive.symm ▸ j.property
      exact (mem_filter.mp yes).2
    have occupied (j : s) : (E n j).support.Nonempty := support_nonempty.mpr fun z =>
      activeDvd j (z ▸ dvd_zero P)
    have near (j : s) (a : S →₀ ℕ) (ha : a ∈ (E n j).support) :
        dist (fun p : S => (a p : ℝ)/T (φ n)) (v j) ≤ ρ :=
      ((valid n).2 j a ha).le.trans fine.le
    have split (j : s) := removeMonomialInBandBall (E n j) (occupied j)
      (T (φ n)) ρ Tpos hp.le (v j) (near j)
    choose m Q point shape degree using split
    let a : I → S →₀ ℕ := fun i => i.elim 0 m
    let N : I → MvPolynomial S K := fun i => i.elim (A (φ n)) (fun j => -(Q j))
    have approx (i : I) : dist (fun p : S => (a i p : ℝ)/T (φ n)) (loc (f i)) ≤ ρ := by
      cases i with
      | none =>
        have e : (fun p : S => (a none p : ℝ)/T (φ n)) = 0 := by
          funext p
          simp [a]
        simpa [e,loc,f] using hp.le
      | some j => exact point j
    have spaced (i j : I) (ne : i ≠ j) : δ/2*T (φ n) ≤
        exponentDistance (fun p => (a i p : ℤ)) (fun p => (a j p : ℤ)) := by
      rw [bandExponentDistance S _ _ Tpos,mul_comm (δ/2)]
      apply mul_le_mul_of_nonneg_left _ Tpos.le
      have d₁ := dist_triangle (loc (f i)) (fun p : S => (a i p : ℝ)/T (φ n)) (loc (f j))
      have d₂ := dist_triangle (fun p : S => (a i p : ℝ)/T (φ n))
        (fun p : S => (a j p : ℝ)/T (φ n)) (loc (f j))
      have h := gap (f i) (f j) (fInj.ne ne)
      have hi := approx i
      have hj := approx j
      rw [dist_comm] at hi
      linarith [min_le_left (δ/4) (ε/(4*C))]
    have cap (i : I) : (N i).totalDegree ≤ ε*T (φ n) ∧ ¬ P ∣ N i := by
      cases i with
      | none => exact ⟨(by exact_mod_cast height (φ n) : ((A (φ n)).totalDegree : ℝ) ≤ H) |>.trans heightA,
          survives (φ n)⟩
      | some j =>
        have nr : ¬ P ∣ Q j := fun dv => activeDvd j ((shape j) ▸ dvd_mul_of_dvd_right dv _)
        refine ⟨?_,fun h => nr (dvd_neg.mp h)⟩
        change ((-(Q j)).totalDegree : ℝ) ≤ _
        rw [totalDegree_neg]
        have d : ((Q j).totalDegree : ℝ) ≤ (Fintype.card S : ℝ) * (⌈2*ρ*T (φ n)⌉₊ : ℝ) :=
          by exact_mod_cast degree j
        have q := (le_div_iff₀ (show 0 < 4*C by positivity)).mp
          (min_le_right (δ/4) (ε/(4*C)))
        have qc : C*(2*ρ) ≤ ε/2 := by linarith
        have sm := mul_le_mul_of_nonneg_right qc Tpos.le
        have ceil := Nat.ceil_lt_add_one (show 0 ≤ 2*ρ*T (φ n) by positivity)
        have less := mul_le_mul_of_nonneg_right (show (Fintype.card S : ℝ) ≤ C by dsimp [C]; linarith)
          (show (0:ℝ) ≤ ⌈2*ρ*T (φ n)⌉₊ by positivity)
        calc
          _ ≤ C * (⌈2*ρ*T (φ n)⌉₊ : ℝ) := d.trans less
          _ ≤ C*(2*ρ*T (φ n)+1) := (mul_lt_mul_of_pos_left ceil Cp).le
          _ = C*(2*ρ)*T (φ n) + C := by ring
          _ ≤ ε*T (φ n) := by linarith
    apply nonzero (T (φ n)) scale (a ∘ enumerate)
      (fun i j ne => spaced _ _ (enumerate.injective.ne ne)) (N ∘ enumerate) (fun i => cap _)
    change P ∣ ∑ i, (fun j => monomial (a j) 1 * N j) (enumerate i)
    rw [Equiv.sum_comp enumerate (fun j => monomial (a j) 1 * N j)]
    have sumEq : (∑ i : I, monomial (a i) 1 * N i) = A (φ n) - ∑ j ∈ s, E n j := by
      rw [Fintype.sum_option]
      change monomial 0 1 * A (φ n) + (∑ j : s, monomial (m j) 1 * -(Q j)) = _
      have sumTerms : (∑ j : s, monomial (m j) 1 * -(Q j)) = -(∑ j ∈ s, E n j) := by
        calc
          _ = ∑ j : s, -(E n j.val) := by
            apply sum_congr rfl
            intro j _
            exact (mul_neg (monomial (m j) (1:K)) (Q j)).trans
              (congrArg (fun R : MvPolynomial S K => -R) (shape j).symm)
          _ = _ := by rw [sum_neg_distrib,sum_coe_sort (s := s) (f := E n)]
      rw [monomial_zero',map_one,one_mul,sub_eq_add_neg]
      exact congrArg (A (φ n) + ·) sumTerms
    rw [sumEq]
    have inactive : P ∣ ∑ j ∈ univ \ s, E n j := by
      apply dvd_sum
      intro j hj
      by_contra nd
      exact (mem_sdiff.mp hj).2 (eqActive ▸ mem_filter.mpr ⟨mem_univ j,nd⟩)
    have rearrange : A (φ n) - ∑ j ∈ s, E n j = D*(W n).1 + ∑ j ∈ univ \ s, E n j := by
      rw [(valid n).1,← sum_sdiff (subset_univ s)]
      change _ + (_ + _) - _ = _
      abel
    rw [rearrange]
    exact dvd_add (dvd_mul_of_dvd_left divD _) inactive
  obtain ⟨n,hn⟩ := (eventually_all.mpr eliminate).exists
  exact hn (active n) rfl

end ArticleI.Manuscript
