import ArticleOne.BContact
noncomputable section
namespace I6B
open ArticleI MvPolynomial
open scoped Classical
variable {S : Alphabet} {M b D : ℕ} {I : Type} [Fintype I]

theorem eval_inj (a : I → Weight S M b D) (hs : Bases S) (hm : 0 < M) (hb : 0 < b)
    (hi : Independent fun i => (a i).seq) : Function.Injective (functionEval (series a)) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro P bad
  by_contra nz
  let h := P.support.sup (fun m => (P.coeff m).natDegree)
  have bound (m) : (P.coeff m).natDegree ≤ h := by
    by_cases mem : m ∈ P.support
    · exact Finset.le_sup (f := fun m => (P.coeff m).natDegree) mem
    rw [notMem_support_iff.mp mem]; simp
  have H := Elim.contact13B hs hm hb a hi P nz bound le_rfl
  rw [eval_map] at H
  have E : eval₂ includeZ (series a) P = 0 := by
    have e : includeZ = polyCoeff.toRingHom := RingHom.ext fun p => (polyCoeff_coe p).symm
    rw [e]
    exact bad
  rw [E,PowerSeries.order_zero] at H
  rw [add_top,top_le_iff] at H
  exact ENat.natCast_ne_top _ H

theorem periodic_rep {u : ℕ → K} {T : ℕ} (ht : 0 < T) (h : HasPeriod T u) :
    Represents (PowerSeries.mk u) (PowerSeries.trunc (T+1)
      (PowerSeries.mk u * (1-PowerSeries.X^T))) (1-Polynomial.X^T) := by
  constructor
  · simp [zero_pow ht.ne']
  rw [Polynomial.coe_sub,Polynomial.coe_one,Polynomial.coe_pow,Polynomial.coe_X,mul_comm]
  apply PowerSeries.ext
  intro n
  rw [Polynomial.coeff_coe,PowerSeries.coeff_trunc]
  split
  · rfl
  exact clear_period h (by omega)

theorem periodic_rational {u : ℕ → K} (p : Periodic u) : PowerSeries.mk u ∈ rational := by
  obtain ⟨T,ht,h⟩ := p
  exact ⟨_,_,periodic_rep ht h⟩

theorem rational_periodic (a : Weight S M b D) (hs : Bases S)
    (r : PowerSeries.mk a.seq ∈ rational) : Periodic a.seq := by
  by_contra hp
  let w := fun _ : Unit => a
  have ind : Independent fun i => (w i).seq := by
    intro c p i
    by_contra ne
    apply hp
    obtain ⟨T,t,h⟩ := p
    refine ⟨T,t,fun n m hn hm eq => ?_⟩
    cases i
    exact mul_left_cancel₀ ne (by simpa [w] using h n m hn hm eq)
  obtain ⟨N,Q,q,E⟩ := r
  have inj := eval_inj w hs a.indexPos a.maskPos ind
  have null : (C Q * X () : MvPolynomial Unit (Polynomial K)) = C N := by
    apply inj
    rw [functionEval,map_mul,eval₂Hom_C,eval₂Hom_X',eval₂Hom_C]
    change polyCoeff Q * _ = polyCoeff N
    rw [polyCoeff_coe,polyCoeff_coe]
    exact E
  have e := congrArg (pderiv ()) null
  have z : Q = 0 := by
    apply C_injective Unit
    simpa [pderiv_mul] using e
  simp [z] at q

theorem series_combination (a : I → Weight S M b D) (c : I → K) :
    PowerSeries.mk (fun n => ∑ i, c i * (a i).seq n) = ∑ i, c i • series a i := by
  apply PowerSeries.ext
  intro n
  simp [series]

theorem class_zero (a : I → Weight S M b D) (hs : Bases S) (hm : 0 < M) (hb : 0 < b)
    (c : I → K) :
    (∑ i, c i • cl (series a i)) = 0 ↔ Periodic (fun n => ∑ i, c i * (a i).seq n) := by
  rw [← show cl (PowerSeries.mk (fun n => ∑ i, c i * (a i).seq n)) = ∑ i, c i • cl (series a i) from by
    rw [series_combination,map_sum]; simp only [map_smul]]
  rw [cl,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
  refine ⟨?_,periodic_rational⟩
  have E := funext (combine_seq a hm hb c)
  rw [← E]
  exact rational_periodic _ hs

theorem functional_K (a : I → Weight S M b D) (hs : Bases S) (hm : 0 < M) (hb : 0 < b) :
    R1.functionalDegree (series a) = (classRank (series a) : Cardinal) := by
  apply R1.functionalDegree_eq
  intro J _ f li
  apply eval_inj (a ∘ f) hs hm hb
  intro c hp
  apply Fintype.linearIndependent_iff.mp li c
  exact (class_zero (a ∘ f) hs hm hb c).mpr hp
end I6B
