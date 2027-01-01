import ArticleOne.I4ContactoResultant
open ArticleI MvPolynomial Finset
open scoped Classical
namespace I4Contacto
noncomputable section
variable {S : Alphabet}
abbrev Params (S : Alphabet) := MvPolynomial (Bool × Expn S) K
def genericForm (t : Finset (Expn S)) (i : Bool) : MvPolynomial S (Params S) :=
  ∑ b ∈ t, monomial b (X (i,b))

lemma specializeForm (t : Finset (Expn S)) (i : Bool) (P : MvPolynomial S K)
    (φ : Params S →+* K) (ev : ∀ b, φ (X (i,b)) = P.coeff b) (h : P.support ⊆ t) :
    MvPolynomial.map φ (genericForm t i) = P := by
  unfold genericForm
  rw [map_sum]
  simp only [map_monomial,ev]
  refine Eq.trans (sum_subset h ?_).symm (as_sum P).symm
  intro b _ hb
  rw [notMem_support_iff.mp hb,map_zero]

theorem boundedBezout (x : S) (t : Finset (Expn S)) :
    ∃ H : ℕ, ∀ D N : MvPolynomial S K, D.support ⊆ t → N.support ⊆ t →
      0 < degreeOf x D →
      Polynomial.resultant (splitX x K D) (splitX x K N) ≠ 0 →
      ∃ A C Q : MvPolynomial S K, Q ≠ 0 ∧ (∀ b ∈ Q.support, b x = 0) ∧
        A*N + C*D = Q ∧ (∀ j, degreeOf j A ≤ H) ∧ (∀ j, degreeOf j C ≤ H) := by
  let d := fun m : ℕ => genericForm (t.filter (fun b => b x ≤ m)) true
  let n := genericForm t false
  let M := t.sup (fun b => b x)
  let T := ↥((range (M+1)).filter (fun j => 0 < degreeOf x (d j)))
  choose h cert using fun m : T => uniformBezout x (d m) n (mem_filter.mp m.property).2
  refine ⟨univ.sup h,?_⟩
  intro D N sd sn pd nz
  let φ : Params S →+* K := eval (fun z => if z.1 then D.coeff z.2 else N.coeff z.2)
  let m := degreeOf x D
  have ed : MvPolynomial.map φ (d m) = D :=
    specializeForm _ _ _ _ (by intro b; simp [φ]) (fun b hb =>
      mem_filter.mpr ⟨sd hb,monomial_le_degreeOf x hb⟩)
  have en : MvPolynomial.map φ n = N := specializeForm _ _ _ _ (by intro b; simp [φ]) sn
  have eq : degreeOf x (d m) = m := by
    apply le_antisymm
    · apply degreeOf_le_iff.mpr
      intro b hb
      obtain ⟨i,hi,bi⟩ := mem_biUnion.mp (MvPolynomial.support_sum hb)
      have e := mem_singleton.mp (support_monomial_subset bi)
      rw [e]
      exact (mem_filter.mp hi).2
    · have l := degreeMap φ (d m) x
      rwa [ed] at l
  have small : m ≤ M := degreeOf_le_iff.mpr fun b hb => le_sup (f := fun z => z x) (sd hb)
  let j : T := ⟨m,mem_filter.mpr ⟨mem_range.mpr (by omega),by rw [eq]; exact pd⟩⟩
  have c := cert j φ
  have ej : MvPolynomial.map φ (d j.val) = D := ed
  rw [ej,en] at c
  obtain ⟨A,C,Q,q,flat,bez,a,b⟩ := c eq.symm nz
  have l := le_sup (f := h) (mem_univ j)
  exact ⟨A,C,Q,q,flat,bez,fun i => (a i).trans l,fun i => (b i).trans l⟩
