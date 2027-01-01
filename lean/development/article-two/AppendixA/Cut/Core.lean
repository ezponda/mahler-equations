import AppendixA.Cut.Data
import AppendixA.Cut.Val
import AppendixA.Cut.Arc

/-!
# Run 192 · the cut without Kollár

`cut_core`: for `X` prime of degree `H`, `Q ∉ X` of degree `≤ T`, an arc with `μ(X) ≥ w`,
`ν(Q) ≥ w`, `w > 0`, some minimal prime `X'` of `X + (Q)` has `w ≤ HT · μ(X')`
(Corte.md, audited in round 188), given a valued algebraically closed field `ArcVal C Ω`.

Proof. `noether_data` gives `U` finite on the cut and `(U, u)` covering `C[x]/X`. The fiber
`F` of the cut over `U(y)` is finite and integral. For each `t ∈ F` with `t ≠ y`, `sep` gives
a condition on `b`; with `weighted`'s condition, choose `b` and `L = u + Σ bᵢxᵢ`. The
eliminant `R` of `(U, L, Q)` has degree `≤ HT`; `R₀(B) = R(U(y), B, 0)` has a unit
coefficient (else every `b' ∈ C` gives a point of the finite fiber over `U(y(0))` with
`L = b'`) and `ord R₀(L(y)) ≥ w`. `root_near` gives a root `β = L(t)`, `t ∈ F`, with
`v(L(y) − β)^{HT} ≤ γ^w`; `sep` turns this into `v(yᵢ − tᵢ)^{HT} ≤ γ^w`, and `diff` into
`v(f(y))^{HT} ≤ γ^w` for `f` in a minimal prime `X' ⊆ I(t)`.
-/

noncomputable section

namespace A192

open MvPolynomial OAI.NumberTheory.Transcendence.PeriodRelations.Groebner A173 A152 A158 A186

variable {C : Type*} [Field C] {σ : Type*} [Fintype σ]

lemma natDegree_aeval_le {S : Type*} [CommRing S] [Algebra C S] {m : ℕ}
    (g : Fin m → Polynomial S) (hg : ∀ j, (g j).natDegree ≤ 1) (R : MvPolynomial (Fin m) C) :
    (aeval g R).natDegree ≤ R.totalDegree := by
  rw [aeval_def, eval₂_eq']
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun d hd => ?_
  refine (Polynomial.natDegree_mul_le).trans ?_
  have h0 : (algebraMap C (Polynomial S) (R.coeff d)).natDegree = 0 := by
    rw [Polynomial.algebraMap_apply]; exact Polynomial.natDegree_C _
  rw [h0, zero_add]
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  refine le_trans (Finset.sum_le_sum fun j _ => Polynomial.natDegree_pow_le) ?_
  refine le_trans (Finset.sum_le_sum fun j _ => Nat.mul_le_mul_left (d j) (hg j)) ?_
  simp only [mul_one]
  have := le_totalDegree hd
  rwa [Finsupp.sum_fintype _ _ (fun _ => rfl)] at this

/-- Points of `V(R)` lift to points of `X` (`lift_point` along `(U, L, Q)`). -/
lemma point_of_root {X : Ideal (MvPolynomial σ C)} {Q : MvPolynomial σ C} {e : ℕ}
    (U : Fin e → MvPolynomial σ C) (L : MvPolynomial σ C) (R : MvPolynomial (Fin (e + 2)) C)
    (hint : ∀ a : MvPolynomial σ C ⧸ X, (aeval (fun j => Ideal.Quotient.mk X
      ((Fin.snoc (Fin.snoc U L) Q : Fin (e + 2) → MvPolynomial σ C) j)) :
        MvPolynomial (Fin (e + 2)) C →ₐ[C] _).toRingHom.IsIntegralElem a)
    (hker : RingHom.ker (phiP (Fin.snoc (Fin.snoc U L) Q : Fin (e + 2) → MvPolynomial σ C) X) =
      Ideal.span {R})
    {K : Type*} [Field K] [IsAlgClosed K] [Algebra C K] (c : Fin e → K) (β : K)
    (hR : aeval (Fin.snoc (Fin.snoc c β) 0 : Fin (e + 2) → K) R = 0) :
    ∃ t : σ → K, (∀ f ∈ X ⊔ Ideal.span {Q}, aeval t f = 0) ∧ (∀ j, aeval t (U j) = c j) ∧
      aeval t L = β := by
  classical
  set W : Fin (e + 2) → MvPolynomial σ C := Fin.snoc (Fin.snoc U L) Q with hW
  set p : Fin (e + 2) → K := Fin.snoc (Fin.snoc c β) 0 with hp
  obtain ⟨ψ, hψ⟩ := lift_point (fun j => Ideal.Quotient.mk X (W j)) hint p (fun f hf => by
    have hf' : f ∈ RingHom.ker (phiP W X) := by
      rw [RingHom.mem_ker, ← aeval_mk_eq_phiP]; exact hf
    rw [hker] at hf'
    obtain ⟨g, rfl⟩ := Ideal.mem_span_singleton'.mp hf'
    rw [map_mul, hR, mul_zero])
  set t : σ → K := fun i => ψ (Ideal.Quotient.mk X (MvPolynomial.X i)) with ht
  have hmk : ∀ g : MvPolynomial σ C, ψ (Ideal.Quotient.mk X g) = aeval t g := by
    have : ψ.comp (Ideal.Quotient.mk X) = (aeval t : MvPolynomial σ C →ₐ[C] K).toRingHom := by
      refine MvPolynomial.ringHom_ext (fun a => ?_) (fun i => ?_)
      · have h1 := hψ (MvPolynomial.C a)
        rw [aeval_C, aeval_C] at h1
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, aeval_C]
        rw [← h1]; rfl
      · simp [ht]
    exact fun g => congrArg (fun F : MvPolynomial σ C →+* K => F g) this
  have hWj : ∀ j, ψ (Ideal.Quotient.mk X (W j)) = p j := fun j => by
    have := hψ (MvPolynomial.X j); rwa [aeval_X, aeval_X] at this
  refine ⟨t, fun f hf => ?_, fun j => ?_, ?_⟩
  · obtain ⟨a, ha, q, hq, rfl⟩ := Submodule.mem_sup.mp hf
    obtain ⟨h, rfl⟩ := Ideal.mem_span_singleton'.mp hq
    have h1 : ψ (Ideal.Quotient.mk X a) = 0 := by
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha, map_zero]
    have h2 : ψ (Ideal.Quotient.mk X Q) = 0 := by
      have := hWj (Fin.last (e + 1))
      rwa [hW, Fin.snoc_last, hp, Fin.snoc_last] at this
    rw [← hmk, map_add, map_add, h1, map_mul, map_mul, h2, mul_zero, add_zero]
  · rw [← hmk]
    have := hWj (Fin.castSucc (Fin.castSucc j))
    rwa [hW, Fin.snoc_castSucc, Fin.snoc_castSucc, hp, Fin.snoc_castSucc, Fin.snoc_castSucc]
      at this
  · rw [← hmk]
    have := hWj (Fin.castSucc (Fin.last e))
    rwa [hW, Fin.snoc_castSucc, Fin.snoc_last, hp, Fin.snoc_castSucc, Fin.snoc_last] at this

/-- The constant-coefficient map as an algebra map. -/
def ccA : PowerSeries C →ₐ[C] C :=
  { (PowerSeries.constantCoeff : PowerSeries C →+* C) with
    commutes' := fun r => by simp }

lemma snoc_comp {α β : Type*} {n : ℕ} (φ : α → β) (f : Fin n → α) (a : α) :
    (fun j => φ ((Fin.snoc f a : Fin (n + 1) → α) j)) = Fin.snoc (fun j => φ (f j)) (φ a) := by
  funext j
  induction j using Fin.lastCases with
  | last => simp
  | cast j => simp

lemma snoc2_congr {α : Type*} {n : ℕ} {f f' : Fin n → α} {a a' b b' : α} (hf : f = f')
    (ha : a = a') (hb : b = b') :
    (Fin.snoc (Fin.snoc f a) b : Fin (n + 2) → α) = Fin.snoc (Fin.snoc f' a') b' := by
  subst hf ha hb; rfl

variable [IsAlgClosed C]

/-- **The cut without Kollár.** -/
theorem cut_core {Ω : Type*} [Field Ω] [IsAlgClosed Ω] [Algebra C Ω] (A : ArcVal C Ω)
    (arc : σ → PowerSeries C) (X : Ideal (MvPolynomial σ C)) (Q : MvPolynomial σ C)
    (H T w : ℕ) (hX : X.IsPrime) (hH : deg X = H) (hQ : Q ∉ X) (hT : Q.totalDegree ≤ T)
    (hw : 0 < w) (hμ : (w : ℕ∞) ≤ mu arc X) (hν : (w : ℕ∞) ≤ nu arc Q) :
    ∃ X' ∈ (X ⊔ Ideal.span {Q}).minimalPrimes, (w : ℕ∞) ≤ ((H * T : ℕ) : ℕ∞) * mu arc X' := by
  classical
  set J := X ⊔ Ideal.span {Q} with hJdef
  have hJw := le_nu_of_mem_sup arc hμ hν
  have hw0 : ¬(w : ℕ∞) ≤ 0 := by
    intro h; have : w ≤ 0 := by exact_mod_cast h
    omega
  have hJ : J ≠ ⊤ := by
    intro h
    have h1 : (1 : MvPolynomial σ C) ∈ J := by rw [h]; exact Submodule.mem_top
    have := hJw 1 h1
    rw [nu_one] at this
    exact hw0 this
  have hT1 : 1 ≤ T := by
    by_contra h
    push Not at h
    have hT0 : Q.totalDegree = 0 := by omega
    obtain ⟨x, hx⟩ : ∃ x, Q = MvPolynomial.C x := ⟨_, totalDegree_eq_zero_iff_eq_C.mp hT0⟩
    have hx0 : x ≠ 0 := by
      rintro rfl; exact hQ (by rw [hx, map_zero]; exact zero_mem _)
    have hu : IsUnit Q := by
      rw [hx]; exact (isUnit_iff_ne_zero.mpr hx0).map (MvPolynomial.C : C →+* MvPolynomial σ C)
    rw [nu_unit arc hu] at hν
    exact hw0 hν
  obtain ⟨e, U, u, hdim, hUs, hus, hMon, hcov⟩ := noether_data hX hQ hJ
  have hzy : ∀ j, (Fin.snoc (fun j => Ideal.Quotient.mk X (U j)) (Ideal.Quotient.mk X u) :
      Fin (e + 1) → MvPolynomial σ C ⧸ X) j ∈ gen (k := C) (coord X) := by
    intro j
    induction j using Fin.lastCases with
    | last => rw [Fin.snoc_last]; exact mk_mem_gen_of_mem_span X hus
    | cast j => rw [Fin.snoc_castSucc]; exact mk_mem_gen_of_mem_span X (hUs j)
  obtain ⟨c, hc0, hcb⟩ := weighted (coord X) _ hzy hcov
  obtain ⟨uc, huc⟩ := (Submodule.mem_span_range_iff_exists_fun C).mp hus
  -- the valuation
  set v := A.V.valuation with hv
  set γ := v (A.ι PowerSeries.X) with hγ
  set yΩ : σ → Ω := fun i => A.ι (arc i) with hyΩ
  have hyΩ1 : ∀ i, v (yΩ i) ≤ 1 := fun i => A.le_one _
  have hιaeval : ∀ f : MvPolynomial σ C, A.ι (aeval arc f) = aeval yΩ f := fun f =>
    comp_aeval_apply arc A.ι f
  set cU : Fin e → Ω := fun j => A.ι (aeval arc (U j)) with hcU
  have hcU1 : ∀ j, v (cU j) ≤ 1 := fun j => A.le_one _
  -- the fiber over `U(y)`
  set F := {t : σ → Ω | (∀ f ∈ J, aeval t f = 0) ∧ ∀ j, aeval t (U j) = cU j} with hFdef
  have hF : F.Finite := finite_fiber J U hMon cU
  choose Pm hPm hPJ using hMon
  have hFint : ∀ t ∈ F, ∀ i, v (t i) ≤ 1 := by
    rintro t ⟨htJ, htU⟩ i
    have h := htJ _ (hPJ i)
    rw [eval_monic_rel] at h
    have hc : (fun j => aeval t (U j)) = cU := funext htU
    rw [hc] at h
    refine monic_root A.V ((hPm i).map _) (fun k => ?_) h
    rw [Polynomial.coeff_map]
    exact (A.diff cU cU hcU1 hcU1 1 (fun j => by rw [sub_self, map_zero]; exact zero_le) _).2.1
  -- the separating conditions
  have hsep : ∀ t ∈ F, ∃ ℓ : MvPolynomial σ C, ℓ ≠ 0 ∧ ∀ b : σ → C, eval b ℓ ≠ 0 →
      ∀ i, v (yΩ i - t i) ≤ v (∑ j, algebraMap C Ω (uc j + b j) * (yΩ j - t j)) := by
    intro t ht
    refine sep A.V A.val_C (fun i => yΩ i - t i) (fun i => ?_) uc
    rw [sub_eq_add_neg]
    exact (Valuation.map_add _ _ _).trans (max_le (hyΩ1 i) (by
      rw [Valuation.map_neg]; exact hFint t ht i))
  choose! ℓ hℓ0 hℓ using hsep
  set g := c * ∏ t ∈ hF.toFinset, ℓ t with hg
  have hg0 : g ≠ 0 := mul_ne_zero hc0 (Finset.prod_ne_zero_iff.mpr fun t ht =>
    hℓ0 t (hF.mem_toFinset.mp ht))
  obtain ⟨b, hb⟩ : ∃ b : σ → C, eval b g ≠ 0 := by
    by_contra h
    push Not at h
    exact hg0 (MvPolynomial.funext fun x => by rw [h x, map_zero])
  have hbc : eval b c ≠ 0 := fun h => hb (by rw [hg, map_mul, h, zero_mul])
  have hbℓ : ∀ t ∈ F, eval b (ℓ t) ≠ 0 := fun t ht h => hb (by
    rw [hg, map_mul, map_prod, Finset.prod_eq_zero (hF.mem_toFinset.mpr ht) h, mul_zero])
  -- the linear form `L`
  set L : MvPolynomial σ C := u + ∑ i, b i • MvPolynomial.X i with hL
  have hLs : L ∈ Submodule.span C (Set.range (MvPolynomial.X : σ → MvPolynomial σ C)) :=
    Submodule.add_mem _ hus (Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
  have haevalL : ∀ s : σ → Ω, aeval s L = ∑ j, algebraMap C Ω (uc j + b j) * s j := by
    intro s
    rw [hL, ← huc, map_add, map_sum, map_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, map_smul, aeval_X, map_add, add_mul, Algebra.smul_def, Algebra.smul_def]
  set w' : Fin (e + 1) → MvPolynomial σ C := Fin.snoc U L with hw'
  have hcov' : GCover C (coord X) (fun j => Ideal.Quotient.mk X (w' j)) := by
    have h1 := hcb b hbc
    have h2 : (fun j => Ideal.Quotient.mk X (w' j)) =
        (Fin.snoc (fun i : Fin e => (Fin.snoc (fun j => Ideal.Quotient.mk X (U j))
          (Ideal.Quotient.mk X u) : Fin (e + 1) → _) (Fin.castSucc i))
          ((Fin.snoc (fun j => Ideal.Quotient.mk X (U j)) (Ideal.Quotient.mk X u) :
            Fin (e + 1) → _) (Fin.last e) + ∑ i, b i • coord X i) : Fin (e + 1) → _) := by
      rw [hw', snoc_comp]
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
      congr 1
      rw [hL, map_add, map_sum]
      congr 1
    rw [h2]; exact h1
  have hw'1 : ∀ j, (w' j).totalDegree ≤ 1 := by
    intro j
    induction j using Fin.lastCases with
    | last => rw [hw', Fin.snoc_last]; exact totalDegree_le_one_of_mem_span hLs
    | cast j => rw [hw', Fin.snoc_castSucc]; exact totalDegree_le_one_of_mem_span (hUs j)
  obtain ⟨R, hker, hRp, hRdeg⟩ := eliminant hX hdim hH hT1 hQ hT w' hw'1 hcov'
  set W : Fin (e + 2) → MvPolynomial σ C := Fin.snoc w' Q with hW
  have hint : ∀ a : MvPolynomial σ C ⧸ X, (aeval (fun j => Ideal.Quotient.mk X (W j)) :
      MvPolynomial (Fin (e + 2)) C →ₐ[C] _).toRingHom.IsIntegralElem a := by
    have hc2 : GCover C (coord X) (fun j => Ideal.Quotient.mk X (W j)) := by
      refine hcov'.mono_right (Submodule.span_le.mpr ?_)
      rintro _ (rfl | ⟨j, rfl⟩)
      · exact one_mem_gen _
      · have := mem_gen (k := C) (fun j => Ideal.Quotient.mk X (W j)) (Fin.castSucc j)
        simpa [hW] using this
    obtain ⟨G, hG⟩ := hc2.cover
    exact isIntegral_cover (coord X) (hyall_coord X) _ G hG
  -- `R₀(B) = R(U(y), B, 0)`
  set pts : Fin (e + 2) → Polynomial (PowerSeries C) :=
    Fin.snoc (Fin.snoc (fun j => Polynomial.C (aeval arc (U j))) Polynomial.X) 0 with hpts
  set R₀ := aeval pts R with hR₀
  -- a unit coefficient
  have hunit : ∃ k, IsUnit (R₀.coeff k) := by
    by_contra hnu
    push Not at hnu
    set y0 : σ → C := fun i => PowerSeries.constantCoeff (arc i) with hy0
    set F0 := {t : σ → C | (∀ f ∈ J, aeval t f = 0) ∧
      ∀ j, aeval t (U j) = aeval y0 (U j)} with hF0
    have hF0f : F0.Finite := finite_fiber J U (fun i => ⟨Pm i, hPm i, hPJ i⟩) _
    have hzero : ∀ b' : C, aeval (Fin.snoc (Fin.snoc (fun j => aeval y0 (U j)) b') 0 :
        Fin (e + 2) → C) R = 0 := by
      intro b'
      set κ : Polynomial (PowerSeries C) →ₐ[C] C :=
        (ccA).comp ((Polynomial.aeval (PowerSeries.C b')).restrictScalars C) with hκ
      have h1 : κ R₀ = aeval (Fin.snoc (Fin.snoc (fun j => aeval y0 (U j)) b') 0 :
          Fin (e + 2) → C) R := by
        rw [hR₀, comp_aeval_apply, hpts, snoc_comp, snoc_comp]
        refine congrArg (fun q => aeval q R) (snoc2_congr (funext fun j => ?_) ?_ (map_zero κ))
        · show ccA (Polynomial.aeval (PowerSeries.C b') (Polynomial.C (aeval arc (U j)))) =
            aeval y0 (U j)
          rw [Polynomial.aeval_C, Algebra.algebraMap_self, RingHom.id_apply]
          exact comp_aeval_apply arc ccA (U j)
        · show ccA (Polynomial.aeval (PowerSeries.C b') Polynomial.X) = b'
          rw [Polynomial.aeval_X]
          exact PowerSeries.constantCoeff_C b'
      rw [← h1, hκ, AlgHom.comp_apply, AlgHom.restrictScalars_apply, Polynomial.aeval_def,
        Polynomial.eval₂_eq_sum_range, map_sum]
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [map_mul]
      have : ccA (algebraMap (PowerSeries C) (PowerSeries C) (R₀.coeff k)) = 0 := by
        show PowerSeries.constantCoeff (R₀.coeff k) = 0
        by_contra h0
        exact hnu k (PowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr h0))
      rw [this, zero_mul]
    choose tb htbJ htbU htbL using fun b' : C => point_of_root (Q := Q) U L R hint hker (fun j => aeval y0 (U j)) b' (hzero b')
    have hinj : Function.Injective fun b' : C => (⟨tb b', htbJ b', htbU b'⟩ : F0) := by
      intro b1 b2 h
      have := congrArg (fun s : F0 => aeval (s : σ → C) L) h
      simp only at this
      rwa [htbL, htbL] at this
    haveI := hF0f.to_subtype
    haveI := Finite.of_injective _ hinj
    exact not_finite C
  -- the polynomial in `Ω`
  set P : Polynomial Ω := R₀.map (A.ι : PowerSeries C →+* Ω) with hP
  have hPc : ∀ k, v (P.coeff k) ≤ 1 := fun k => by rw [hP, Polynomial.coeff_map]; exact A.le_one _
  have hPu : ∃ k, v (P.coeff k) = 1 := by
    obtain ⟨k, hk⟩ := hunit
    exact ⟨k, by rw [hP, Polynomial.coeff_map]; exact A.unit _ hk⟩
  have hR₀deg : R₀.natDegree ≤ H * T := by
    refine (natDegree_aeval_le pts (fun j => ?_) R).trans hRdeg
    induction j using Fin.lastCases with
    | last => simp [hpts]
    | cast j =>
      induction j using Fin.lastCases with
      | last => simp [hpts]
      | cast j =>
        rw [hpts, Fin.snoc_castSucc, Fin.snoc_castSucc, Polynomial.natDegree_C]
        exact zero_le_one
  have hPdeg : P.natDegree ≤ H * T := (Polynomial.natDegree_map_le).trans hR₀deg
  set a := aeval arc L with ha
  set α := A.ι a with hα
  -- `ord R₀(L(y)) ≥ w`
  have hord : (w : ℕ∞) ≤ (R₀.eval a).order := by
    set pq : Fin (e + 2) → PowerSeries C :=
      Fin.snoc (Fin.snoc (fun j => aeval arc (U j)) a) (aeval arc Q) with hpq
    set p0 : Fin (e + 2) → PowerSeries C :=
      Fin.snoc (Fin.snoc (fun j => aeval arc (U j)) a) 0 with hp0
    have hev : R₀.eval a = aeval p0 R := by
      have : R₀.eval a = ((Polynomial.aeval a).restrictScalars C : Polynomial (PowerSeries C) →ₐ[C] _)
          R₀ := by
        rw [AlgHom.restrictScalars_apply, Polynomial.coe_aeval_eq_eval]
      rw [this, hR₀, comp_aeval_apply, hpts, snoc_comp, snoc_comp, hp0]
      refine congrArg (fun q => aeval q R) (snoc2_congr (funext fun j => ?_) ?_ (map_zero _))
      · show (Polynomial.aeval a) (Polynomial.C (aeval arc (U j))) = aeval arc (U j)
        rw [Polynomial.aeval_C, Algebra.algebraMap_self, RingHom.id_apply]
      · show (Polynomial.aeval a) Polynomial.X = a
        rw [Polynomial.aeval_X]
    have hq : aeval pq R = aeval arc (aeval W R) := by
      rw [comp_aeval_apply, hW, snoc_comp, hw', snoc_comp]
    have hWX : aeval W R ∈ X := by
      have : R ∈ RingHom.ker (phiP W X) := by rw [hker]; exact Ideal.mem_span_singleton_self R
      have h0 : Ideal.Quotient.mk X (aeval W R) = 0 := RingHom.mem_ker.mp this
      exact Ideal.Quotient.eq_zero_iff_mem.mp h0
    have h1 : (w : ℕ∞) ≤ (aeval pq R).order := by
      rw [hq]; exact hμ.trans (mu_le_nu arc hWX)
    have h2 : aeval pq R - aeval p0 R ∈ Ideal.span {aeval arc Q} := by
      set I := Ideal.span {aeval arc Q} with hI
      have e1 : ∀ p : Fin (e + 2) → PowerSeries C, Ideal.Quotient.mk I (aeval p R) =
          aeval (fun j => Ideal.Quotient.mk I (p j)) R := fun p =>
        comp_aeval_apply p (Ideal.Quotient.mkₐ C I) R
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero, e1, e1]
      refine congrArg (fun q => aeval q R) ?_
      rw [hpq, hp0, snoc_comp, snoc_comp, snoc_comp, snoc_comp]
      refine snoc2_congr rfl rfl ?_
      rw [map_zero]
      exact (Ideal.Quotient.eq_zero_iff_mem).mpr (Ideal.mem_span_singleton_self _)
    obtain ⟨h, hh⟩ := Ideal.mem_span_singleton'.mp h2
    have h3 : (w : ℕ∞) ≤ (aeval pq R - aeval p0 R).order := by
      rw [← hh]
      exact hν.trans (le_add_self.trans (PowerSeries.le_order_mul h _))
    rw [hev]
    have : aeval p0 R = aeval pq R + -(aeval pq R - aeval p0 R) := by ring
    rw [this]
    refine le_trans (le_min h1 ?_) (PowerSeries.min_order_le_order_add _ _)
    rwa [PowerSeries.order_neg]
  have hPα : v (P.eval α) ≤ γ ^ w := by
    rw [hP, Polynomial.eval_map, hα]
    show v (Polynomial.eval₂ (A.ι : PowerSeries C →+* Ω) ((A.ι : PowerSeries C →+* Ω) a) R₀) ≤ _
    rw [Polynomial.eval₂_at_apply]
    exact A.val_le_of_order hord
  have hlt : v (P.eval α) < 1 := lt_of_le_of_lt hPα (pow_lt_one₀ zero_le A.lt_one hw.ne')
  obtain ⟨β, hβr, hβ1, hβN⟩ := root_near A.V P hPc hPu α (A.le_one _) hPdeg hlt
  -- the root comes from a point of the fiber
  have hβ0 : aeval (Fin.snoc (Fin.snoc cU β) 0 : Fin (e + 2) → Ω) R = 0 := by
    have hP0 : P ≠ 0 := by
      intro h0
      obtain ⟨k, hk⟩ := hPu
      rw [h0, Polynomial.coeff_zero, map_zero] at hk
      exact zero_ne_one hk
    have hroot := (Polynomial.mem_roots hP0).mp hβr
    set κ : Polynomial (PowerSeries C) →ₐ[C] Ω :=
      Polynomial.eval₂AlgHom A.ι β (fun _ => Commute.all _ _) with hκ
    have h1 : κ R₀ = P.eval β := by
      rw [hP, Polynomial.eval_map]; rfl
    have h2 : aeval (Fin.snoc (Fin.snoc cU β) 0 : Fin (e + 2) → Ω) R = κ R₀ := by
      rw [hR₀, comp_aeval_apply, hpts, snoc_comp, snoc_comp]
      refine congrArg (fun q => aeval q R)
        (snoc2_congr (funext fun j => ?_) ?_ (map_zero κ).symm)
      · show cU j = Polynomial.eval₂ (A.ι : PowerSeries C →+* Ω) β (Polynomial.C (aeval arc (U j)))
        rw [Polynomial.eval₂_C]; rfl
      · show β = Polynomial.eval₂ (A.ι : PowerSeries C →+* Ω) β Polynomial.X
        rw [Polynomial.eval₂_X]
    rw [h2, h1]; exact hroot
  obtain ⟨t, htJ, htU, htL⟩ := point_of_root (Q := Q) U L R hint hker cU β hβ0
  have htF : t ∈ F := ⟨htJ, htU⟩
  -- the component through `t`
  have hJt : J ≤ RingHom.ker (aeval t : MvPolynomial σ C →ₐ[C] Ω).toRingHom := fun f hf =>
    RingHom.mem_ker.mpr (htJ f hf)
  haveI : (RingHom.ker (aeval t : MvPolynomial σ C →ₐ[C] Ω).toRingHom).IsPrime :=
    RingHom.ker_isPrime _
  obtain ⟨X', hX', hX't⟩ := Ideal.exists_minimalPrimes_le hJt
  refine ⟨X', hX', ?_⟩
  obtain ⟨f, hfX', hfμ⟩ := mu_attained arc X'
  rw [← hfμ]
  have hft : aeval t f = 0 := RingHom.mem_ker.mp (hX't hfX')
  have hαβ : α - β = ∑ j, algebraMap C Ω (uc j + b j) * (yΩ j - t j) := by
    rw [hα, ha, hιaeval, haevalL, ← htL, haevalL, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hM : ∀ i, v (yΩ i - t i) ≤ v (α - β) := by
    rw [hαβ]; exact hℓ t htF b (hbℓ t htF)
  have hf1 := (A.diff yΩ t hyΩ1 (hFint t htF) _ hM f).1
  rw [hft, sub_zero, ← hιaeval] at hf1
  have hfin : v (A.ι (aeval arc f)) ^ (H * T) ≤ γ ^ w :=
    (pow_le_pow_left₀ zero_le hf1 _).trans (hβN.trans hPα)
  have := A.order_of_val hfin
  simpa [nu] using this

end A192
