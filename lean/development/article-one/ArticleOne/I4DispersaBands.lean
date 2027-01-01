import ArticleOne.I4DispersaConstruct
noncomputable section
namespace I4Dispersa
open Finset
open scoped Classical
open Matrix MvPolynomial
variable {k ι R J : Type} [Field k] [CommRing R] [Fintype J] {N M H c U d g b : ℕ}

def Bands (v : Fin N → ι → k) (H c U b : ℕ) :=
  ∀ L : (ι → k) →ₗ[k] k, L ≠ 0 →
    let T := univ.filter fun n => L (v n) ≠ 0
    b * (T.filter fun n => n.val ≤ c*H).card ≤ T.card ∧
    b * (T.filter fun n => U < n.val).card ≤ T.card ∧
    ∀ y : ℕ, b * (T.filter fun n => n.val ≤ c*y ∧ y ≤ c*n.val).card ≤ T.card

theorem bandUnion (v : Fin N → ι → k) (bands : Bands v H c U b)
    (r : Multiset ℕ) (hr : r.card ≤ d) (L : (ι → k) →ₗ[k] k) (ne : L ≠ 0) :
    b * (univ.filter fun n => L (v n) ≠ 0 ∧ Bad H c U r n.val).card ≤
      (d+2) * (univ.filter fun n => L (v n) ≠ 0).card := by
  let T := univ.filter fun n => L (v n) ≠ 0
  let A := T.filter fun n => n.val ≤ c*H
  let B := T.filter fun n => U < n.val
  let E (y : ℕ) := T.filter fun n => n.val ≤ c*y ∧ y ≤ c*n.val
  obtain ⟨ha,hb,he⟩ := bands L ne
  have sub : (univ.filter fun n => L (v n) ≠ 0 ∧ Bad H c U r n.val) ⊆
      (A ∪ B) ∪ r.toFinset.biUnion E := by
    intro n hn
    obtain ⟨hu,nz,bad⟩ := mem_filter.mp hn
    have ht : n ∈ T := mem_filter.mpr ⟨hu,nz⟩
    rcases bad with a|z|⟨y,hy,h⟩
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨ht,a⟩))
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨ht,z⟩))
    · exact mem_union_right _ (mem_biUnion.mpr ⟨y,Multiset.mem_toFinset.mpr hy,
        mem_filter.mpr ⟨ht,h⟩⟩)
  have tail : b * (r.toFinset.biUnion E).card ≤ d*T.card := by
    calc
      _ ≤ b * ∑ y ∈ r.toFinset, (E y).card := Nat.mul_le_mul_left _ card_biUnion_le
      _ ≤ ∑ _y ∈ r.toFinset, T.card := by rw [mul_sum]; exact sum_le_sum fun y _ => he y
      _ ≤ _ := by
        rw [sum_const,smul_eq_mul]
        exact Nat.mul_le_mul_right _ ((Multiset.toFinset_card_le r).trans hr)
  have le := (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_union_le A B) _))
  apply (Nat.mul_le_mul_left b le).trans
  rw [Nat.mul_add,Nat.mul_add]
  exact (Nat.add_le_add (Nat.add_le_add ha hb) tail).trans (by change T.card + T.card + d*T.card ≤ (d+2)*T.card; nlinarith)

theorem sparseContact (A : Matrix (Fin (M+1)) J R)
    (red : R →+* k) (onto : Function.Surjective red)
    (emb : R →+* ℂ) (faith : Function.Injective emb)
    (hg : 1 ≤ g) (hc : g*(d+1) ≤ c) (v : Fin N → ι → k)
    (span : ∀ L : (ι → k) →ₗ[k] k, L ≠ 0 → ∃ n, L (v n) ≠ 0)
    (top : H+d*U ≤ M)
    (gap : ∀ x y : Fin N, v x ≠ 0 → v y ≠ 0 → y.val < x.val → x.val ≤ g*(x.val-y.val))
    (margin : 2*(d+2)*d < b) (bands : Bands v H c U b)
    (p : ℕ) [CharP k p] (hp : p.Prime) (lt : d < p) (size : (d : Cardinal) ≤ Cardinal.mk k)
    (matrix : ∀ u : J → k, u ≠ 0 → ∃ (S : Finset Label) (F : Label → MvPolynomial ι k),
      S.Nonempty ∧ (∀ l ∈ S, (F l).IsHomogeneous l.2 ∧ F l ≠ 0 ∧ l.1 ≤ H ∧ l.2 ≤ d) ∧
      ∀ i : Fin (M+1), ((A.map red) *ᵥ u) i =
        (∑ l ∈ S, aeval (truncG v) (F l) * Polynomial.X^l.1).coeff i.val)
    (z : J → ℂ) (hz : z ≠ 0) : ∃ i, ((A.map emb) *ᵥ z) i ≠ 0 := by
  refine productContact (H := H) A red onto emb faith hg hc v span ?_ z hz
  intro u hu
  obtain ⟨S,F,hs,pr,eq⟩ := matrix u hu
  obtain ⟨P,ep⟩ := construct v S hs F (fun l h => (pr l h).1) (fun l h => (pr l h).2.1)
    (fun l h => factorialNZ k p hp (lt_of_le_of_lt (pr l h).2.2.2 lt))
    (fun l h => le_trans (by exact_mod_cast (pr l h).2.2.2) size)
    (fun l h => (pr l h).2.2) (by nlinarith) top gap margin (bandUnion v bands)
  exact ⟨P,fun i => by rw [ep]; exact eq i⟩
end I4Dispersa
