import Core.Return166
import Core.Affine138
import Core.Dense135
namespace II168
open MvPolynomial II127 II129 II132
variable {Ω E I : Type} [Field Ω] [Field E]

private theorem trEval (ι : Ω →+* E) (x : I → E) (y : I → Ω) (P : MvPolynomial I Ω) :
    eval₂Hom ι x (tr y P) = eval₂Hom ι (x + ι ∘ y) P := by
  induction P using induction_on with
  | C a => simp [tr]
  | add p q hp hq => simp only [map_add,hp,hq]
  | mul_X p i ih =>
    rw [map_mul,map_mul,ih,map_mul]
    simp [tr]

private theorem point [Fintype I] [IsAlgClosed Ω] (P : MvPolynomial I Ω)
    (irr : Irreducible P) : ∃ z, eval z P = 0 := by
  have pr : (Ideal.span {P}).IsPrime :=
    (Ideal.span_singleton_prime irr.ne_zero).mpr (irreducible_iff_prime.mp irr)
  by_contra! h
  apply pr.one_notMem
  rw [← MvPolynomial.IsPrime.vanishingIdeal_zeroLocus (K := Ω)
    (Ideal.span {P}),mem_vanishingIdeal_iff]
  intro x hx
  exact (h x ((mem_zeroLocus_iff.mp hx) P (Ideal.subset_span (by simp)))).elim

private theorem extEval [Fintype I] [Infinite Ω] (ι : Ω →+* E) (x : I → E)
    (P : MvPolynomial I Ω) (R : I → Polynomial Ω)
    (h : ∀ y, eval y P = ∑ i, (R i).eval (y i)) :
    eval₂Hom ι x P = ∑ i, (R i).eval₂ ι (x i) := by
  have eq : P = ∑ i, (R i).sum fun n b => C b * (X i)^n := by
    apply MvPolynomial.funext
    intro y
    simp only [h,Polynomial.eval_eq_sum,Polynomial.sum,map_sum,map_mul,map_pow,eval_C,eval_X]
  rw [eq]
  simp [Polynomial.eval₂_eq_sum,Polynomial.sum]

variable [Fintype I] [LinearOrder (Option I)] [IsAlgClosed Ω]
theorem addRel (l : ℕ) [Fact l.Prime] [CharP Ω l] (ι : Ω →+* E)
    (P : MvPolynomial (Option I) Ω) (irr : Irreducible P) (x : Option I → E)
    (ker : ∀ Q, eval₂Hom ι x Q = 0 ↔ P ∣ Q)
    (H : AddSubgroup (Option I → Ω))
    (dense : ∀ c : MvPolynomial I Ω, (∀ y ∈ H, eval (y ∘ some) c = 0) → c = 0)
    (stab : ∀ k ∈ H, ∀ Q, eval₂Hom ι (x + ι ∘ k) Q = 0 ↔ eval₂Hom ι x Q = 0)
    (σ : Ω ≃+* Ω) (L : Option I → MvPolynomial (Option I) Ω) (add : ∀ i, additive (L i))
    (u : Option I → Ω) (forward : ∀ x, eval x P = 0 →
      eval (u + fun i => eval (σ ∘ x) (L i)) P = 0)
    (cap : ∀ i j, (axis (L i) j).natDegree ≤ l)
    (lo : ∀ i j, i < j → (axis (L i) j).coeff 1 = 0)
    (diag : ∀ i, (axis (L i) i).coeff 1 ≠ 0) :
    ∃ R : Option I → Polynomial Ω,
      (∀ i x y, (R i).eval (x+y) = (R i).eval x + (R i).eval y) ∧
      (∃ i, (R i).coeff 1 ≠ 0) ∧ (∃ b : Ω, ∑ i, (R i).eval₂ ι (x i) = ι b) ∧
      ∃ a b : Ω, a ≠ 0 ∧ ∀ y, ∑ i, (R i).eval (eval y (L i)) =
        a * (∑ i, ((R i).map σ.toRingHom).eval (y i)) +
        b * (∑ i, ((R i).map σ.toRingHom).eval (y i))^l := by
  obtain ⟨z,hz⟩ := point P irr
  have van := (ker P).mpr (dvd_refl _)
  have inside (y) (hy : y ∈ H) : eval (y+z) P = 0 := by
    have d : P ∣ tr y P := (ker _).mp ((trEval ι x y P).trans ((stab y hy P).mpr van))
    rw [add_comm,← evalTr]
    obtain ⟨B,hB⟩ := d
    rw [hB,map_mul,hz,zero_mul]
  obtain ⟨ir,B,hB⟩ := II136.coset P irr H dense z inside
  obtain ⟨decomp,pows,lin⟩ := II130.hypersurface l B _ ir (fun y => by rw [hB,evalTr])
  have ad (i) (v w : Ω) : (axis (tr z P) i).eval (v+w) =
      (axis (tr z P) i).eval v + (axis (tr z P) i).eval w := by
    simp only [Polynomial.eval_eq_sum,Polynomial.sum_def,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro n hn
    obtain ⟨k,rfl⟩ := pows i n hn
    rw [add_pow_char_pow,mul_add]
  refine ⟨axis (tr z P),ad,lin,?_,?_⟩
  · have eq : tr z P = P + C (eval z (tr z P)) := by
      apply MvPolynomial.funext
      intro y
      rw [evalTr,map_add,eval_C,← show eval (y + -z) (tr z P) = eval y P by
        rw [evalTr,neg_add_cancel_right]]
      rw [← evalTr, decomp,decomp (y + -z),decomp z,← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [← ad,Pi.add_apply,Pi.neg_apply,neg_add_cancel_right]
    refine ⟨eval z (tr z P),?_⟩
    rw [← extEval ι x _ _ decomp]
    conv_lhs => rw [eq,map_add,van,zero_add]
    simp
  · obtain ⟨a,b,ha,e⟩ := II138.affine l P irr H dense z inside σ L add u forward cap lo diag
    refine ⟨a,b,ha,?_⟩
    intro y
    have d := congrArg (eval y) e
    rw [II134.sub,decomp,map_add,map_mul,map_mul,map_pow,eval_C,eval_C,II134.twisted,
      decomp,map_sum] at d
    have E (i) : ((axis (tr z P) i).map σ.toRingHom).eval (y i) =
        σ ((axis (tr z P) i).eval ((σ.symm ∘ y) i)) := by
      have t := Polynomial.eval_map_apply (p:=axis (tr z P) i) σ.toRingHom (σ.symm (y i))
      simpa using t
    simp only [E]
    exact d
end II168
