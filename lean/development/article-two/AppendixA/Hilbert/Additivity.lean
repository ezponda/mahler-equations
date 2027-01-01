import AppendixA.Hilbert.Restrict

/-!
# Run 160 · additivity of the degree and Bézout's sum (mult.tex 84–95)

* `degreeAdd : DegreeAddStatement C σ`: for distinct primes of one dimension `d`,
  `deg (∩ P) = Σ deg P`.
* `bezoutStatement : BezoutStatement C σ`: elementary Bézout, both halves.

Route. Distinct primes of one dimension are incomparable (`dim_lt_of_lt`). Prime avoidance
gives the multipliers of `hilb_add_le_inf`, so `Σ h_P(m) ≤ h_∩(m + c)`; with
`h_∩(m) ≤ Σ h_P(m)` the Hilbert polynomials have the same degree and leading coefficient
(openai/math `Growth.compare_degree`, `Growth.compare_coeff`). For Bézout's sum, the reduced
union of the chosen components contains `X ∩ {Q = 0}`, and the vendored `cut` compares
leading coefficients with `h_X(m + e) − h_X(m)`.
-/

noncomputable section

namespace A160

open MvPolynomial A152 A158 Filter Module
open OAI.NumberTheory.Transcendence.PeriodRelations.Groebner

universe u v

variable {C : Type u} [Field C] {σ : Type v}

section
variable [Finite σ]

lemma dim_nat {P : Ideal (MvPolynomial σ C)} (hP : P.IsPrime) : ∃ k : ℕ, dim P = k := by
  obtain ⟨p, hp⟩ := exists_isHilbPoly P
  exact ⟨p.natDegree, dim_eq hP hp⟩

omit [Finite σ] in
lemma dim_le_of_le {P P' : Ideal (MvPolynomial σ C)} (h : P ≤ P') : dim P' ≤ dim P :=
  ringKrullDim_le_of_surjective (Ideal.Quotient.factor h) (Ideal.Quotient.factor_surjective h)

/-- A prime strictly containing a prime `P` has smaller dimension. -/
lemma dim_lt_of_lt {P P' : Ideal (MvPolynomial σ C)} (hP : P.IsPrime) (hP' : P'.IsPrime)
    (hlt : P < P') : dim P' < dim P := by
  obtain ⟨a, haP', haP⟩ := SetLike.exists_of_lt hlt
  have hle : P ⊔ Ideal.span {a} ≤ P' :=
    sup_le hlt.le ((Ideal.span_singleton_le_iff_mem _).2 haP')
  obtain ⟨X', hX', hX'P'⟩ := Ideal.exists_minimalPrimes_le hle
  obtain ⟨hdim, -⟩ := section_dim_deg hP haP (le_refl a.totalDegree) hX'
  have h1 := dim_le_of_le hX'P'
  obtain ⟨k, hk⟩ := dim_nat hP
  obtain ⟨j, hj⟩ := dim_nat hX'.1.1
  rw [hk, hj] at hdim
  rw [hj] at h1
  rw [hk]
  have hjk : j + 1 = k := by exact_mod_cast hdim
  have : ((j : ℕ) : WithBot ℕ∞) < (k : WithBot ℕ∞) := by exact_mod_cast (show j < k by omega)
  exact h1.trans_lt this

lemma eq_of_le_of_dim_eq {P P' : Ideal (MvPolynomial σ C)} (hP : P.IsPrime) (hP' : P'.IsPrime)
    (h : P ≤ P') (hd : dim P = dim P') : P = P' := by
  by_contra hne
  exact (dim_lt_of_lt hP hP' (lt_of_le_of_ne h hne)).ne hd.symm

theorem hilb_finset_inf_le (S : Finset (Ideal (MvPolynomial σ C))) (m : ℕ) :
    hilb (S.inf id) m ≤ ∑ p ∈ S, hilb p m := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [hilb_top]
  | insert P S hPS ih =>
    rw [Finset.inf_insert, Finset.sum_insert hPS]
    exact (hilb_inf_le _ _ m).trans (Nat.add_le_add_left ih _)

/-- Superadditivity with a shift, for pairwise incomparable primes. -/
theorem exists_shift (S : Finset (Ideal (MvPolynomial σ C))) (hS : ∀ p ∈ S, p.IsPrime)
    (hinc : ∀ p ∈ S, ∀ p' ∈ S, p ≤ p' → p = p') :
    ∃ c : ℕ, ∀ m, ∑ p ∈ S, hilb p m ≤ hilb (S.inf id) (m + c) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0, fun m => by simp⟩
  | insert P S hPS ih =>
    have hP := hS P (Finset.mem_insert_self P S)
    have hS' : ∀ p ∈ S, p.IsPrime := fun p hp => hS p (Finset.mem_insert_of_mem hp)
    have hinc' : ∀ p ∈ S, ∀ p' ∈ S, p ≤ p' → p = p' := fun p hp p' hp' =>
      hinc p (Finset.mem_insert_of_mem hp) p' (Finset.mem_insert_of_mem hp')
    obtain ⟨c, hc⟩ := ih hS' hinc'
    have h1 : ¬ S.inf id ≤ P := by
      rw [hP.inf_le']
      rintro ⟨Q, hQ, hQP⟩
      have := hinc Q (Finset.mem_insert_of_mem hQ) P (Finset.mem_insert_self P S) hQP
      exact hPS (this ▸ hQ)
    obtain ⟨g, hgS, hgP⟩ := SetLike.not_le_iff_exists.mp h1
    have h2 : ¬ (P : Set (MvPolynomial σ C)) ⊆
        ⋃ i ∈ (↑S : Set (Ideal (MvPolynomial σ C))), ((id i : Ideal (MvPolynomial σ C)) : Set _) := by
      rw [Ideal.subset_union_prime (f := id) P P (fun i hi _ _ => hS' i hi)]
      rintro ⟨Q, hQ, hPQ⟩
      have := hinc P (Finset.mem_insert_self P S) Q (Finset.mem_insert_of_mem hQ) hPQ
      exact hPS (this ▸ hQ)
    obtain ⟨g', hg'P, hg'S⟩ := Set.not_subset.mp h2
    have hg'S' : ∀ Q ∈ S, g' ∉ Q := fun Q hQ hg' =>
      hg'S (Set.mem_biUnion (Finset.mem_coe.mpr hQ) hg')
    have hgI : ∀ f, g * f ∈ P → f ∈ P := fun f hf => (hP.mem_or_mem hf).resolve_left hgP
    have hg'J : ∀ f, g' * f ∈ S.inf id → f ∈ S.inf id := by
      intro f hf
      rw [Submodule.mem_finsetInf] at hf ⊢
      exact fun Q hQ => ((hS' Q hQ).mem_or_mem (hf Q hQ)).resolve_left (hg'S' Q hQ)
    refine ⟨c + max g.totalDegree g'.totalDegree, fun m => ?_⟩
    rw [Finset.sum_insert hPS, Finset.inf_insert, ← add_assoc]
    calc hilb P m + ∑ p ∈ S, hilb p m ≤ hilb P (m + c) + hilb (S.inf id) (m + c) :=
          add_le_add (hilb_mono P (Nat.le_add_right m c)) (hc m)
      _ ≤ hilb (P ⊓ S.inf id) (m + c + max g.totalDegree g'.totalDegree) :=
          hilb_add_le_inf P (S.inf id) g g' hgS hgI hg'P hg'J (le_max_left _ _)
            (le_max_right _ _) (m + c)

lemma coeff_pos' {I : Ideal (MvPolynomial σ C)} {r : Polynomial ℚ} (hr : IsHilbPoly I r)
    (hI : I ≠ ⊤) : 0 < r.coeff r.natDegree := by
  have : Nontrivial (MvPolynomial σ C ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr hI
  exact Vendor.ImageDegree.coeff_pos ((isHilbPoly_iff I r).1 hr)

omit [Finite σ] in
lemma hilb_ev_shift {I : Ideal (MvPolynomial σ C)} {r : Polynomial ℚ} (hr : IsHilbPoly I r)
    (c : ℕ) :
    ∀ᶠ m : ℕ in atTop, (Polynomial.taylor (c : ℚ) r).eval (m : ℚ) = (hilb I (m + c) : ℚ) := by
  have := (tendsto_add_atTop_nat c).eventually hr
  filter_upwards [this] with m hm
  rw [Polynomial.taylor_eval]
  push_cast at hm
  exact hm

/-- Hilbert polynomial of a reduced union of distinct primes of one dimension. -/
theorem add_poly (S : Finset (Ideal (MvPolynomial σ C))) (hne : S.Nonempty) (d : ℕ)
    (hS : ∀ p ∈ S, p.IsPrime ∧ dim p = d) :
    ∃ r, IsHilbPoly (S.inf id) r ∧ r.natDegree = d ∧
      projectiveDegree r = ∑ p ∈ S, deg p := by
  classical
  have hinc : ∀ p ∈ S, ∀ p' ∈ S, p ≤ p' → p = p' := fun p hp p' hp' h =>
    eq_of_le_of_dim_eq (hS p hp).1 (hS p' hp').1 h ((hS p hp).2.trans (hS p' hp').2.symm)
  obtain ⟨c, hc⟩ := exists_shift S (fun p hp => (hS p hp).1) hinc
  choose! hp hhp using fun p (_ : p ∈ S) => exists_isHilbPoly p
  have hdeg : ∀ p ∈ S, (hp p).natDegree = d := fun p hpS => by
    have h := dim_eq (hS p hpS).1 (hhp p hpS)
    rw [(hS p hpS).2] at h
    exact_mod_cast h.symm
  have hcoeff : ∀ p ∈ S, 0 < (hp p).coeff d := fun p hpS => by
    have h := coeff_pos' (hhp p hpS) (hS p hpS).1.ne_top
    rwa [hdeg p hpS] at h
  set P := ∑ p ∈ S, hp p with hPdef
  obtain ⟨r, hr⟩ := exists_isHilbPoly (S.inf id)
  have hPdeg : P.natDegree ≤ d :=
    Polynomial.natDegree_sum_le_of_forall_le _ _ (fun p hpS => (hdeg p hpS).le)
  have hPc : P.coeff d = ∑ p ∈ S, (hp p).coeff d := Polynomial.finsetSum_coeff _ _ _
  have hPpos : 0 < P.coeff d := hPc ▸ Finset.sum_pos hcoeff hne
  have hall : ∀ᶠ m : ℕ in atTop, ∀ p ∈ S, (hp p).eval (m : ℚ) = (hilb p m : ℚ) :=
    (Filter.eventually_all_finset S).2 hhp
  have hup : ∀ᶠ m : ℕ in atTop, r.eval (m : ℚ) ≤ P.eval (m : ℚ) := by
    filter_upwards [hr, hall] with m h1 h2
    rw [h1, hPdef, Polynomial.eval_finsetSum, Finset.sum_congr rfl h2]
    exact_mod_cast hilb_finset_inf_le S m
  have hlow : ∀ᶠ m : ℕ in atTop, P.eval (m : ℚ) ≤ (Polynomial.taylor (c : ℚ) r).eval (m : ℚ) := by
    filter_upwards [hilb_ev_shift hr c, hall] with m h1 h2
    rw [h1, hPdef, Polynomial.eval_finsetSum, Finset.sum_congr rfl h2]
    exact_mod_cast hc m
  have hne' : S.inf id ≠ ⊤ := by
    obtain ⟨p, hpS⟩ := hne
    exact ne_top_of_le_ne_top (hS p hpS).1.ne_top (Finset.inf_le hpS)
  have hrdeg : r.natDegree = d := by
    apply le_antisymm
    · have := Growth.compare_degree le_rfl (coeff_pos' hr hne') hup
      omega
    · have := Growth.compare_degree hPdeg hPpos hlow
      rwa [Polynomial.natDegree_taylor] at this
  have hrc : r.coeff d = P.coeff d := by
    apply le_antisymm
    · exact Growth.compare_coeff hrdeg.le hPdeg hup
    · have := Growth.compare_coeff hPdeg (by rw [Polynomial.natDegree_taylor]; exact hrdeg.le) hlow
      rw [← hrdeg] at this ⊢
      rwa [Polynomial.coeff_taylor_natDegree] at this
  refine ⟨r, hr, hrdeg, ?_⟩
  rw [Finset.sum_congr rfl (fun p hpS => deg_eq (hhp p hpS))]
  simp only [projectiveDegree, Polynomial.leadingCoeff, hrdeg, hrc, hPc, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun p hpS => by rw [hdeg p hpS])

omit [Finite σ] in
lemma deg_top : deg (⊤ : Ideal (MvPolynomial σ C)) = 0 := by
  have h : IsHilbPoly (⊤ : Ideal (MvPolynomial σ C)) 0 :=
    Eventually.of_forall fun m => by simp [hilb_top]
  rw [deg_eq h]
  simp [projectiveDegree]

end

theorem degreeAdd [Fintype σ] : DegreeAddStatement C σ := by
  intro S d hS
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp [deg_top]
  · obtain ⟨r, hr, -, h⟩ := add_poly S hne d hS
    rw [deg_eq hr, h]

/-- **Elementary Bézout** (mult.tex 84–95), both halves. Any field. -/
theorem bezoutStatement [Fintype σ] : BezoutStatement C σ := by
  intro X Q e d hX hd hQ he _
  refine ⟨bezout_pure hX hd hQ he, fun S hS => ?_⟩
  classical
  have hX0 : 0 ≤ deg X := (deg_pos hX.ne_top).le
  rcases S.eq_empty_or_nonempty with rfl | ⟨X₀, hX₀⟩
  · simp only [Finset.sum_empty]; positivity
  have hpure := bezout_pure hX hd hQ he
  obtain ⟨d', hd'⟩ := dim_nat (hS hX₀).1.1
  have hd'd : d' + 1 = d := by
    have h := hpure X₀ (hS hX₀); rw [hd'] at h; exact_mod_cast h
  have hdimS : ∀ p ∈ S, p.IsPrime ∧ dim p = d' := fun p hp => by
    refine ⟨(hS hp).1.1, ?_⟩
    obtain ⟨k, hk⟩ := dim_nat (hS hp).1.1
    have h := hpure p (hS hp)
    rw [hk] at h ⊢
    have : k + 1 = d := by exact_mod_cast h
    congr 1; omega
  obtain ⟨r, hr, hrdeg, hrsum⟩ := add_poly S ⟨X₀, hX₀⟩ d' hdimS
  obtain ⟨pX, hpX⟩ := exists_isHilbPoly X
  have hpXdeg : pX.natDegree = d := by
    have h := dim_eq hX hpX; rw [hd] at h; exact_mod_cast h.symm
  have hXS : X ≤ S.inf id := Finset.le_inf fun p hp => le_sup_left.trans (hS hp).1.2
  have hQS : Q ∈ S.inf id := Submodule.mem_finsetInf.mpr fun p hp =>
    (hS hp).1.2 (Ideal.mem_sup_right (Ideal.mem_span_singleton_self Q))
  have hne' : S.inf id ≠ ⊤ := ne_top_of_le_ne_top (hS hX₀).1.1.ne_top (Finset.inf_le hX₀)
  have : X.IsPrime := hX
  have : Nontrivial (MvPolynomial σ C ⧸ S.inf id) := Ideal.Quotient.nontrivial_iff.mpr hne'
  set f := Ideal.Quotient.factorₐ C hXS
  have hfx : ⇑f ∘ coord X = coord (S.inf id) := by funext i; rfl
  have hq : IsHilbertPoly C (⇑f ∘ coord X) r := by rw [hfx]; exact (isHilbPoly_iff _ r).1 hr
  have ha : Ideal.Quotient.mk X Q ∈ productsLe C (coord X) e := by
    rw [← aeval_coord_apply]; exact aeval_productsLe he _
  have hne : Ideal.Quotient.mk X Q ≠ 0 := by rwa [Ne, Ideal.Quotient.eq_zero_iff_mem]
  have h0 : f (Ideal.Quotient.mk X Q) = 0 := by
    change Ideal.Quotient.mk (S.inf id) Q = 0
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hQS
  have hcut := (Vendor.ImageDegree.cut ((isHilbPoly_iff X pX).1 hpX) hq
    (Vendor.ImageDegree.cut_hilbert f ha hne h0)).2 (by rw [hpXdeg, hrdeg]; omega)
  rw [← hrsum, mul_comm, deg_eq hpX]
  exact hcut

end A160
