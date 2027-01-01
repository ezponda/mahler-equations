import Exact.Collision

/-! The integer collision for all sufficiently large dense lists of centres.
There is no independence hypothesis and no required spacing of centres. -/
noncomputable section
namespace ArticleI
open MvPolynomial
open scoped Classical

theorem stepRoom {m M H C k l a : ℕ} (e : m*M^3 ≤ C*H)
    (large : C*(2*k*l) < M) (small : 2*k*(l+a+1) ≤ H) :
    k*(l*(m+1)+a+1) ≤ H := by
  have v := prefixRoom e large
  nlinarith only [v,small]

theorem shortRelation {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (ne : p ≠ q)
    {α : K} (ha : InDisc α) : ShortRelation {p,q} α := by
  intro I _ f _ R hr hs a b hb
  obtain ⟨s,C,make⟩ := commonPrefix hp hq ne hs a ha.2
  obtain ⟨t,u,l,shift⟩ := shiftedRelation R
  let S := insert α (s ∪ t)
  have st : s ⊆ S := Finset.Subset.trans Finset.subset_union_left (Finset.subset_insert _ _)
  have tt : t ⊆ S := Finset.Subset.trans Finset.subset_union_right (Finset.subset_insert _ _)
  obtain ⟨k,d,_,_,caps⟩ := capChoice I S u hb
  let r := Fintype.card (Cube I d)
  refine ⟨Fintype.card I*d+1,r+3,4+b+k+C*(2*k*l)+2*k*(l+r+1),by omega,?_⟩
  intro M H hm lo hi v val E range nd den
  have mp : 0 < M := by omega
  have mh : M < H := lt_of_lt_of_le Nat.lt_two_pow_self lo
  obtain ⟨m,e,⟨F⟩⟩ := make M H mp hi
  let D := F.D.eval α
  have w (i) : Weight S m (D*v i) := by
    have eq : D*v i = (F.N i).eval α := by
      apply embed.injective
      rw [map_mul]
      exact specializationIdentity ⟨F.zero,F.equation i⟩ (val i)
    rw [eq]
    exact weightExtend st (F.numCost i)
  obtain ⟨A,box,g,eq⟩ := shift S tt m D v (weightExtend st F.denCost) w
  have nz : A ≠ 0 := by
    have h : MvPolynomial.C (D^u)*R ≠ 0 := mul_ne_zero (C_ne_zero.mpr (pow_ne_zero _ F.regular)) hr
    intro z
    rw [z,map_zero] at eq
    exact h eq.symm
  have sm : k*(l*(m+1)+r+1) ≤ H := stepRoom e (by omega) (by omega)
  obtain ⟨T,ht,size⟩ := caps E H M _ (by omega) (by omega) den sm
  have le : M^2/b ≤ H := (Nat.div_le_self _ _).trans ((squareBelow (by omega)).trans lo)
  obtain ⟨c,cost,nonzero,div⟩ := collision (show α ∈ S from Finset.mem_insert_self _ _)
    box g nz range nd le ht (by omega) size
  refine ⟨candidate E c,nonzero,candidateOffer range c cost (slotSize I d mp hi range nd),?_⟩
  rw [candidateImage]
  exact dvd_trans (show R ∣ translateBack v A by rw [eq];exact dvd_mul_left _ _) (map_dvd _ div)
end ArticleI
