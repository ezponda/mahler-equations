import AppendixA.Cut.Core

/-!
# Lemma A.3 of Article II-R10 (`mult:projection`): finite projection of a graph

Printed statement. Let `X ⊆ 𝔸ⁿ_C` be irreducible of dimension `d` and degree `H`
over an algebraically closed field `C`, and let `D = X ∩ {Q = 0}` be nonempty and
proper in `X`, with `deg Q ≤ T`. There are `d − 1` linear forms `U` giving a
finite map on `D` such that, for a general linear form `λ`, the map
`(U, λ, Q) : X → 𝔸^{d+1}` is finite onto an irreducible hypersurface of degree at
most `HT`.

Formal statement (`StableII.projection`), with `X` given by its prime ideal and
`d = e + 1`:

* `U : Fin e → C[x]` are linear forms (in the span of the variables) and
  `MonicOver (X ⊔ (Q)) U`: every coordinate satisfies, modulo the ideal of `D`,
  a monic equation over `C[U]` — the map `U` is finite on `D`;
* there are a linear form `u` and a nonzero polynomial `c` such that for every
  `b` with `c(b) ≠ 0` ("general"), with `λ = u + Σ bᵢ xᵢ`:
  * every element of `C[X]` is integral over `C[U, λ]` — the map `(U, λ)` is
    finite on `X`, hence so is `(U, λ, Q)`;
  * the kernel of `C[t₁, …, t_{d+1}] → C[X]`, `t ↦ (U, λ, Q)`, is `(R)` with `R`
    prime and `deg R ≤ HT`;
  * "onto": every zero `p` of `R` over any algebraically closed extension `K`
    of `C` is `(U, λ, Q)(t)` for a point `t ∈ X(K)`.

"Nonempty and proper" is `X ⊔ (Q) ≠ ⊤` (Nullstellensatz) and `Q ∉ X`; no lower
bound on `T` is assumed (it follows from these two hypotheses).

The proof assembles the components of the historical development that the
proof of `A192.cut_core` uses internally: `A192.noether_data`, `A192.weighted`,
`A192.eliminant` and `A192.isIntegral_cover`. It replaces, as the formal
counterpart of A.3, the historical row that printed the axioms of
`A152.KollarStatement` (a definition of a different statement).
-/

noncomputable section
namespace StableII
open MvPolynomial OAI.NumberTheory.Transcendence.PeriodRelations.Groebner A173 A152 A158 A186 A192
universe u v w
variable {C : Type u} [Field C] {σ : Type v}

/-- Points of `R = 0` lift along a map `W : X → 𝔸^m` over which `C[X]` is integral
and whose kernel is `(R)`. -/
theorem graph_point {X : Ideal (MvPolynomial σ C)} {m : ℕ} (W : Fin m → MvPolynomial σ C)
    (R : MvPolynomial (Fin m) C)
    (hint : ∀ a : MvPolynomial σ C ⧸ X, (aeval (fun j => Ideal.Quotient.mk X (W j)) :
      MvPolynomial (Fin m) C →ₐ[C] _).toRingHom.IsIntegralElem a)
    (hker : RingHom.ker (phiP W X) = Ideal.span {R})
    {K : Type w} [Field K] [IsAlgClosed K] [Algebra C K] (p : Fin m → K) (hR : aeval p R = 0) :
    ∃ t : σ → K, (∀ f ∈ X, aeval t f = 0) ∧ ∀ j, aeval t (W j) = p j := by
  classical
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
  refine ⟨t, fun f hf => ?_, fun j => ?_⟩
  · rw [← hmk, Ideal.Quotient.eq_zero_iff_mem.mpr hf, map_zero]
  · rw [← hmk]
    have := hψ (MvPolynomial.X j); rwa [aeval_X, aeval_X] at this

variable [IsAlgClosed C] [Fintype σ]

theorem projection {X : Ideal (MvPolynomial σ C)} (hX : X.IsPrime) {H T : ℕ}
    (hH : deg X = H) {Q : MvPolynomial σ C} (hQ : Q ∉ X) (hJ : X ⊔ Ideal.span {Q} ≠ ⊤)
    (hT : Q.totalDegree ≤ T) :
    ∃ (e : ℕ) (U : Fin e → MvPolynomial σ C) (u : MvPolynomial σ C),
      dim X = ((e + 1 : ℕ) : WithBot ℕ∞) ∧
      (∀ j, U j ∈ Submodule.span C (Set.range (MvPolynomial.X : σ → MvPolynomial σ C))) ∧
      u ∈ Submodule.span C (Set.range (MvPolynomial.X : σ → MvPolynomial σ C)) ∧
      MonicOver (X ⊔ Ideal.span {Q}) U ∧
      ∃ c : MvPolynomial σ C, c ≠ 0 ∧ ∀ b : σ → C, eval b c ≠ 0 →
        (∀ a : MvPolynomial σ C ⧸ X,
          (aeval (fun j => Ideal.Quotient.mk X
              ((Fin.snoc U (u + ∑ i, b i • MvPolynomial.X i) : Fin (e + 1) → MvPolynomial σ C) j)) :
            MvPolynomial (Fin (e + 1)) C →ₐ[C] _).toRingHom.IsIntegralElem a) ∧
        ∃ R : MvPolynomial (Fin (e + 2)) C,
          RingHom.ker (phiP (Fin.snoc (Fin.snoc U (u + ∑ i, b i • MvPolynomial.X i)) Q :
            Fin (e + 2) → MvPolynomial σ C) X) = Ideal.span {R} ∧
          Prime R ∧ R.totalDegree ≤ H * T ∧
          ∀ (K : Type w) [Field K] [IsAlgClosed K] [Algebra C K] (p : Fin (e + 2) → K),
            aeval p R = 0 → ∃ t : σ → K, (∀ f ∈ X, aeval t f = 0) ∧
              ∀ j, aeval t ((Fin.snoc (Fin.snoc U (u + ∑ i, b i • MvPolynomial.X i)) Q :
                Fin (e + 2) → MvPolynomial σ C) j) = p j := by
  classical
  have hT1 : 1 ≤ T := by
    by_contra h
    have hT0 : Q.totalDegree = 0 := by omega
    obtain ⟨x, hx⟩ : ∃ x, Q = MvPolynomial.C x := ⟨_, totalDegree_eq_zero_iff_eq_C.mp hT0⟩
    have hx0 : x ≠ 0 := by
      rintro rfl; exact hQ (by rw [hx, map_zero]; exact zero_mem _)
    have hu : IsUnit Q := by
      rw [hx]; exact (isUnit_iff_ne_zero.mpr hx0).map (MvPolynomial.C : C →+* MvPolynomial σ C)
    exact hJ (by rw [Ideal.span_singleton_eq_top.mpr hu, sup_top_eq])
  obtain ⟨e, U, u, hdim, hUs, hus, hMon, hcov⟩ := noether_data hX hQ hJ
  have hzy : ∀ j, (Fin.snoc (fun j => Ideal.Quotient.mk X (U j)) (Ideal.Quotient.mk X u) :
      Fin (e + 1) → MvPolynomial σ C ⧸ X) j ∈ gen (k := C) (coord X) := by
    intro j
    induction j using Fin.lastCases with
    | last => rw [Fin.snoc_last]; exact mk_mem_gen_of_mem_span X hus
    | cast j => rw [Fin.snoc_castSucc]; exact mk_mem_gen_of_mem_span X (hUs j)
  obtain ⟨c, hc0, hcb⟩ := weighted (coord X) _ hzy hcov
  refine ⟨e, U, u, hdim, hUs, hus, hMon, c, hc0, fun b hbc => ?_⟩
  set L : MvPolynomial σ C := u + ∑ i, b i • MvPolynomial.X i with hL
  have hLs : L ∈ Submodule.span C (Set.range (MvPolynomial.X : σ → MvPolynomial σ C)) :=
    Submodule.add_mem _ hus (Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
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
  refine ⟨fun a => ?_, R, hker, hRp, hRdeg, fun K _ _ _ p hp => graph_point W R hint hker p hp⟩
  obtain ⟨G, hG⟩ := hcov'.cover
  exact isIntegral_cover (coord X) (hyall_coord X) _ G hG a

end StableII
