import ArticleOne.I4ContactoExactRotatedDivision

open ArticleI MvPolynomial Finset
open scoped Classical
namespace I4Contacto
noncomputable section

def blockZDegree {Y X : Type} (P : PrivatePolynomial Y X) : ℕ :=
  P.support.sup (fun u => (P.coeff u).support.sup (fun v => v none))

def blockFamilyZDegree {Y X : Type} {k : ℕ} (E : Fin k → PrivatePolynomial Y X) : ℕ :=
  univ.sup (fun i => blockZDegree (E i))

theorem blockFamilyZDegree_le {Y X : Type} {k H : ℕ} (E : Fin k → PrivatePolynomial Y X)
    (bound : ∀ i u, u ∈ (E i).support → ∀ v ∈ ((E i).coeff u).support, v none ≤ H) :
    blockFamilyZDegree E ≤ H := by
  apply Finset.sup_le
  intro i _
  apply Finset.sup_le
  intro u hu
  exact Finset.sup_le (bound i u hu)

theorem blockEquationAtFamilyZDegree {Y : Type} {k r h d : ℕ}
    (E : Fin k → PrivatePolynomial Y (Fin k × Fin r))
    (rule : ∀ i, BlockEquation i h d (E i)) (i : Fin k) :
    BlockEquation i (blockFamilyZDegree E) d (E i) := by
  refine ⟨(rule i).1,?_⟩
  intro u hu
  obtain ⟨inBlock,deg,bound⟩ := (rule i).2 u hu
  refine ⟨inBlock,deg,?_⟩
  intro v hv
  have hh : v none ≤ blockFamilyZDegree E :=
    calc
      v none ≤ ((E i).coeff u).support.sup (fun w => w none) := le_sup (f:=fun w => w none) hv
      _ ≤ blockZDegree (E i) := le_sup (f:=fun t => ((E i).coeff t).support.sup (fun w => w none)) hu
      _ ≤ blockFamilyZDegree E := le_sup (f:=fun j => blockZDegree (E j)) (mem_univ i)
  exact ⟨hh,(bound v hv).2⟩

private theorem privateExponentCoordinate {X : Type} [Fintype X] (v : X →₀ ℕ) (j : X) :
    v j ≤ v.degree := by
  rw [Finsupp.degree_eq_sum]
  exact single_le_sum (f:=fun i => v i) (fun _ _ => Nat.zero_le _) (mem_univ j)

/-- The printed bound for the number of possible surviving monomials. -/
theorem reducedColumnSupportCard {Y : Type} {k r d ℓ : ℕ}
    (R : PrivatePolynomial Y (Blocks k r)) (m : Fin k → BlockExponent k (r+1))
    (localLead : ∀ j, inPrivateBlock j (m j) ∧ (m j).degree ≤ d)
    (reduced : ∀ v ∈ R.support, v.degree ≤ ℓ ∧ avoidsLeading (fun j => m j) v) :
    R.support.card ≤ ((r+1)*d)^k*(ℓ+1)^(k*r) := by
  have minExp (u : R.support) :
      ∀ i : Fin k, ∃ j : Fin (r+1), (u : BlockExponent k (r+1)) (i,j) < d :=
    avoidsLeading_reducedBlock (fun i j => ⟨(privateExponentCoordinate (m i) j).trans (localLead i).2,
      (localLead i).1 j⟩) (reduced u u.property).2
  choose code reconstruct using fun (u : R.support) (i : Fin k) =>
    blockCode (v:=fun j => (u : BlockExponent k (r+1)) (i,j))
      (fun j => (privateExponentCoordinate u (i,j)).trans (reduced u u.property).1) (minExp u i)
  have injective : Function.Injective code := by
    intro u v eq
    apply Subtype.ext
    ext x
    rcases x with ⟨i,j⟩
    exact (congrFun (reconstruct u i) j).symm.trans
      ((congrArg (fun c : Fin k → BlockCode r d ℓ => decodeBlock (c i) j) eq).trans
        (congrFun (reconstruct v i) j))
  have card := Fintype.card_le_of_injective code injective
  simp only [Fintype.card_coe,Fintype.card_fun,BlockCode,Fintype.card_prod,Fintype.card_fin,
    ← mul_assoc (r+1) d,mul_pow,← pow_mul,mul_comm r k] at card
  simpa only [mul_pow] using card

set_option maxHeartbeats 2000000 in
/-- The actual active rotated equations admit the printed grlex division
certificate for every column. The (z)-degree budget uses the maximum
coefficient degree of the equations themselves. -/
theorem grlexColumnsOfRotatedEquations {Y : Type} [Fintype Y] {k r p : ℕ} {y : Y → Series}
    (g : Fin (k+1) → Rot p) (fix : ∀ i, y i ∈ fixedMod p) (hy : contactList y)
    (f : Fin (r+1) → Series) (d : ℕ) :
    let J := Blocks (k+1) r
    let ψ : PrivatePolynomial Y J →+* Series :=
      eval₂Hom (aeval (assign PowerSeries.X y)).toRingHom (privateRows g f)
    ∃ (m : ℕ) (U : Fin (k+1) → Polynomial K), (∀ j, (U j).eval 0 ≠ 0) ∧
      ∀ (H : ℕ) (P : Form (Y ⊕ Fin (r+1))), Degrees H d P →
        (∃ a ∈ P.support, ∃ i, a (some (.inr i)) ≠ 0) →
        ∃ (E : Fin (k+1) → PrivatePolynomial Y J)
          (head : Fin (k+1) → BlockExponent (k+1) (r+1)) (a : Fin (k+1) → Form Y),
          let h₀ := blockFamilyZDegree E
          h₀ ≤ H+m ∧
          (∀ j, ψ (E j) = (U j : Series) * rotate (g j)
            (aeval (assign PowerSeries.X (Sum.elim y f)) P)) ∧
          (∀ j, (ψ (E j)).order = (aeval (assign PowerSeries.X (Sum.elim y f)) P).order) ∧
          (∀ j v, v ∈ (E j).support → v.degree ≤ d ∧
            Degrees (H+m) (d-v.degree) ((E j).coeff v)) ∧
          (∀ j, head j ∈ (E j).support ∧ a j = (E j).coeff (head j) ∧ a j ≠ 0 ∧
            ∀ v ∈ (E j).support, v ≠ head j →
              GrlexBefore (fun i : Fin (r+1) => v (j,i)) (fun i : Fin (r+1) => head j (j,i))) ∧
          ∀ ℓ : ℕ, let b := ℓ*(d+2)^((r+1)+1)
            let D := (∏ j, a j)^b
            D ≠ 0 ∧ ∀ u : BlockExponent (k+1) (r+1), u.degree ≤ ℓ →
              ∃ (R : PrivatePolynomial Y J) (Q : Fin (k+1) → PrivatePolynomial Y J),
                C D * privateMonomial u = R + ∑ j, Q j * E j ∧
                ColumnBounds ((k+1)*b*h₀) ((k+1)*b*d)
                  (fun v => v.degree ≤ ℓ ∧ avoidsLeading (fun j => head j) v) R ∧
                (∀ j, ColumnBounds ((k+1)*b*h₀) ((k+1)*b*d) (fun v => v.degree ≤ ℓ) (Q j)) ∧
                R.support.card ≤ ((r+1)*d)^(k+1)*(ℓ+1)^((k+1)*r) := by
  obtain ⟨m,U,unit,build⟩ := exactRotatedBlockEquations g fix hy f d
  refine ⟨m,U,unit,?_⟩
  intro H P degree active
  obtain ⟨E,eq,bounds,evalEq⟩ := build H P degree active
  have h₀ : blockFamilyZDegree E ≤ H+m :=
    blockFamilyZDegree_le E (fun j u hu v hv => (bounds j u hu v hv).1)
  have grlex := printedGrlexDivision (Nat.succ_pos r) E (blockEquationAtFamilyZDegree E eq)
  obtain ⟨head,a,leading,divide⟩ := grlex
  have sameOrder (j : Fin (k+1)) := (congrArg PowerSeries.order (evalEq j)).trans
    (orderOfUnitRotation (g j) (U j) (unit j) (aeval (assign PowerSeries.X (Sum.elim y f)) P))
  refine ⟨E,head,a,h₀,evalEq,sameOrder,
    fun j v hv => ⟨((eq j).2 v hv).2.1,bounds j v hv⟩,leading,?_⟩
  intro ℓ b D
  obtain ⟨nz,div⟩ := divide ℓ
  refine ⟨nz,?_⟩
  intro u cap
  obtain ⟨R,Q,identity,bR,bQ⟩ := div u cap
  have localLead (j : Fin (k+1)) : inPrivateBlock j (head j) ∧ (head j).degree ≤ d :=
    ⟨((eq j).2 _ (leading j).1).1,((eq j).2 _ (leading j).1).2.1⟩
  exact ⟨R,Q,identity,bR,bQ,reducedColumnSupportCard R head localLead bR.2⟩

end
end I4Contacto
