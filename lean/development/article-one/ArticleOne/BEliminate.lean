import ArticleOne.BRows
import ArticleOne.BReconstruct
noncomputable section
namespace I6B.Elim
open ArticleI
open scoped Classical
variable {A : Type} [CommRing A] [Algebra K A]
variable {a m k r l d H h : ℕ}

def plug (z : A) (X : Fin m → A) :=
  MvPolynomial.eval₂Hom (Polynomial.aeval (R := K) z).toRingHom X

theorem plug_pol (z : A) (X : Fin m → A) (c : Fin (H+1) × Mon m l → K) :
    plug z X (pol c) = ∑ p, c p • (z^p.1.val * ∏ i, X i ^ expVec p.2 i) := by
  rw [plug,pol,map_sum]
  apply Finset.sum_congr rfl
  intro p _
  rw [MvPolynomial.eval₂Hom_monomial,Finsupp.prod_fintype _ _ (by simp)]
  simp [Algebra.smul_def,mul_assoc]

theorem annihilate {J T : Type} [Fintype J] [Fintype T]
    (w : T → A) (v : J → A) (D : A)
    (mem : ∀ i, D * v i ∈ Submodule.span K (Set.range w))
    (dim : Fintype.card T < Fintype.card J) :
    ∃ c : J → K, (∃ i, c i ≠ 0) ∧ D * ∑ i, c i • v i = 0 := by
  choose B eq using fun i => (Submodule.mem_span_range_iff_exists_fun K).mp (mem i)
  have bad : ¬ LinearIndependent K B := by
    intro li
    have := li.fintype_card_le_finrank
    rw [Module.finrank_pi] at this
    exact dim.not_ge this
  obtain ⟨c,z,n⟩ := Fintype.not_linearIndependent_iff.mp bad
  refine ⟨c,n,?_⟩
  have E := congrArg (Fintype.linearCombination K w) z
  rw [map_sum,map_zero] at E
  simp only [map_smul,Fintype.linearCombination_apply,eq] at E
  simpa only [Finset.mul_sum,mul_smul_comm] using E

theorem eliminate (V : Vars A a (R r k) k) (X : Fin (L r k) → A)
    (hr : 0 < r) (hd : 0 < d) (hk : k = 2*(a+r))
    (hx : ∀ i, X i ∈ box V 0 0 1 1)
    (C : A) (hc : C ∈ box V (k*h) (k*d) 0 0)
    (rel : ∀ i, C * (V.u i)^d ∈ box V (k*h) (k*d) d (d-1)) :
    ∃ B : MvPolynomial (Fin (L r k)) (Polynomial K),
      B ≠ 0 ∧ B.totalDegree ≤ ell r k d ∧
      (∀ s, (B.coeff s).natDegree ≤ k*ell r k d*h) ∧
      C^(ell r k d) * plug V.z X B = 0 := by
  let l := ell r k d
  let H := k*l*h
  let v : Col r k d H → A := fun p => V.z^p.1.val * ∏ i, X i ^ expVec p.2 i
  have mem (p : Col r k d H) : C^l * v p ∈ Submodule.span K
      (Set.range (rowTerm (r := r) (d := d) (H := H) V)) := by
    apply rows
    apply box_ind (column_box V X hx p)
    intro s hs
    have red := reduce V C hc hd rel l l s ⟨le_rfl,le_rfl,hs.2.2⟩
    apply Submodule.span_mono _ red
    rintro _ ⟨t,ht,u,rfl⟩
    refine ⟨t,?_,u,rfl⟩
    have z : l*(k*h) = H := by unfold H; ring
    have y : l*(k*d) = k*ell r k d*d := by unfold l; ring
    unfold Fits at hs ht ⊢
    change t.z ≤ 2*H ∧ _ ∧ wt t.w + wt t.u ≤ l ∧ wt t.u ≤ l
    omega
  have dim : Fintype.card (Row a r k d H) < Fintype.card (Col r k d H) := by
    simp only [Row,Col,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,mon_card]
    simpa only [mul_assoc] using count a r k d H hr hd hk
  obtain ⟨c,⟨p,hp⟩,eq⟩ := annihilate _ v _ mem dim
  refine ⟨pol c,?_,(pol_degree c).1,(pol_degree c).2,?_⟩
  · intro z
    apply hp
    rw [← read_pol c p,z]
    simp
  rw [plug_pol]
  exact eq
end I6B.Elim
