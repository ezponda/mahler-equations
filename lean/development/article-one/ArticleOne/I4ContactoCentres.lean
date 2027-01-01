import ArticleOne.I4ContactoGreedy
open ArticleI Finset
open scoped Classical
namespace I4Contacto.Effective

def clash (T : Set ℕ) (G : ℕ) (j k : ℤ) :=
  ∃ t ∈ T, ∃ u ∈ T, j+t ≠ k+u ∧ -(G:ℤ) ≤ j+t-(k+u) ∧ j+t-(k+u) ≤ G

theorem centres {T : Set ℕ} {G H K : ℕ} (A P : Finset ℤ) (pos : A.Nonempty)
    (size : P.card ≤ K*A.card)
    (incl : ∀ a ∈ A, ∀ t ∈ T, ∀ u ∈ T, a-t+u ∈ P)
    (gap : ∀ a ∈ A, ∀ p ∈ P, -(G:ℤ) ≤ a-p → a-p ≤ G → a=p) :
    ∃ E : List ℤ, (∀ j∈E,0≤j∧j≤H) ∧ E.Nodup ∧ H+1 ≤ (1+2*G*K)*E.length ∧
      ∀ j ∈ E, ∀ k ∈ E, ¬ clash T G j k := by
  let D := (Icc (-(G:ℤ)) G).erase 0
  let B := A ∪ (D ×ˢ P).image (fun z => z.1+z.2)
  have cd : D.card = 2*G := by
    unfold D
    rw [card_erase_of_mem (mem_Icc.mpr ⟨by omega,by omega⟩),Int.card_Icc]
    omega
  have b : B.card ≤ (1+2*G*K)*A.card := by
    refine (card_union_le _ _).trans (Nat.add_le_add_left card_image_le _ |>.trans ?_)
    rw [card_product,cd,add_mul,one_mul,mul_assoc (2*G) K]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ size) _
  have sym : ∀ j k, clash T G j k → clash T G k j := by
    rintro j k ⟨t,ht,u,hu,ne,l,r⟩
    exact ⟨u,hu,t,ht,ne.symm,by omega,by omega⟩
  have bad : ∀ j k, clash T G j k → ∀ x : ℤ, x-j ∈ A → x-k ∈ B ∧ x-k ∉ A := by
    rintro j k ⟨t,ht,u,hu,ne,l,r⟩ x hx
    have mem := incl _ hx t ht u hu
    constructor
    · exact mem_union_right _ (mem_image.mpr ⟨(j+t-(k+u),x-j-t+u),
        mem_product.mpr ⟨mem_erase.mpr ⟨by omega,mem_Icc.mpr ⟨l,r⟩⟩,mem⟩,by dsimp;ring⟩)
    intro h
    have := gap _ h _ mem (by omega) (by omega)
    omega
  obtain ⟨E,sub,len,ind⟩ := retain (Icc (0:ℤ) H) A B pos (subset_union_left) b _ sym bad
  refine ⟨E.toList,fun j hj => mem_Icc.mp (sub (mem_toList.mp hj)),nodup_toList _,?_,?_⟩
  · rw [length_toList]
    rw [Int.card_Icc] at len
    omega
  simpa only [mem_toList] using ind
