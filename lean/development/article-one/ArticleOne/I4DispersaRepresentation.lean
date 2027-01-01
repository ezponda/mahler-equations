import ArticleOne.I4DispersaHomogeneous
noncomputable section
namespace I4Dispersa
open Finset
open MvPolynomial
open scoped Classical
variable {k ι : Type} [Field k] {j : ℕ}

theorem word (s : ι →₀ ℕ) (e : j = ∑ i ∈ s.support, s i) :
    ∃ u : Fin j → ι, ∀ b : k, monomial s b = C b * ∏ i, X (u i) := by
  let T := Σ i : s.support, Fin (s i)
  have size : Fintype.card T = j := by
    rw [e]
    simp [T,Fintype.card_sigma,Finset.sum_attach]
  let f := (Fintype.equivFinOfCardEq size).symm
  refine ⟨fun i => (f i).1.val,fun b => ?_⟩
  rw [monomial_eq]
  congr 1
  rw [f.prod_comp (fun i : T => (X i.1.val : MvPolynomial ι k))]
  unfold T
  rw [Fintype.prod_sigma]
  simp [Finsupp.prod]
  rw [Finset.prod_attach s.support (fun i => (X i : MvPolynomial ι k)^s i),prod_X_pow_eq_monomial]

theorem present (F : MvPolynomial ι k) (hom : F.IsHomogeneous j) :
    ∃ (a : Finset (Fin j → ι)) (c : (Fin j → ι) → k), homogeneousPoly a c = F := by
  choose u hu using fun s : F.support =>
    word (k := k) s.val (hom.degree_eq_sum_deg_support s.property)
  have inj : Function.Injective u := by
    intro x y he
    have e := (hu x 1).trans (by rw [he]; exact (hu y 1).symm :
      C (1 : k) * ∏ i, X (u x i) = monomial y.val 1)
    apply Subtype.ext
    by_contra ne
    have := congrArg (fun P : MvPolynomial ι k => P.coeff x.val) e
    simp [coeff_monomial,ne,Ne.symm ne] at this
  let c (t : Fin j → ι) := if h : ∃ s, u s = t then F.coeff h.choose.val else 0
  have hc (s) : c (u s) = F.coeff s.val := by
    unfold c
    rw [dif_pos (show ∃ r, u r = u s from ⟨s,rfl⟩)]
    congr 2
    exact inj (Exists.choose_spec (show ∃ r, u r = u s from ⟨s,rfl⟩))
  refine ⟨univ.image u,c,?_⟩
  rw [homogeneousPoly,sum_image inj.injOn]
  calc
    _ = ∑ s : F.support, monomial s.val (F.coeff s.val) := by
      apply sum_congr rfl
      intro s _
      rw [hc,hu]
    _ = F := by
      exact (Finset.sum_attach F.support (fun i => monomial i (F.coeff i))).trans F.support_sum_monomial_coeff
theorem realPiece (F : MvPolynomial ι k) (hom : F.IsHomogeneous j) (ne : F ≠ 0)
    (h : (j.factorial : k) ≠ 0) (size : (j : Cardinal) ≤ Cardinal.mk k) (t : ℕ) :
    ∃ D : Data ι k (t,j), (∃ V, form D.a D.c V ≠ 0) ∧
      ∀ {N : ℕ} (v : Fin N → ι → k),
      piece t D.a D.c v = aeval (truncG v) F * Polynomial.X^t := by
  obtain ⟨a,c,rfl⟩ := present F hom
  refine ⟨⟨a,c⟩,formNZ a c h size ne,?_⟩
  intro N v
  change piece t a c v = _
  simp [piece,homogeneousPoly,Finset.sum_mul,Polynomial.algebraMap_eq]
end I4Dispersa
