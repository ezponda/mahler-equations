import ArticleOne.I4ContactoGrlexLinearColumns

open ArticleI MvPolynomial Finset
open scoped Classical
namespace I4Contacto
noncomputable section

/-- All private exponents of all the columns, in one finite set. -/
def grlexPrivateSupportUnion {Y I : Type} [Fintype I] {k r : ℕ}
    (R : I → PrivatePolynomial Y (Blocks k r)) :=
  univ.biUnion (fun i => (R i).support)

/-- All pairs of slow and private exponents, after collecting powers of z
into the coefficients of the first matrix. -/
def grlexExpandedSupportUnion {Y I : Type} [Fintype Y] [Fintype I] {k r : ℕ}
    (R : I → PrivatePolynomial Y (Blocks k r)) :=
  univ.biUnion (fun i => (R i).support.biUnion fun v =>
    ((R i).coeff v).support.image (fun a => (fun j : Y => a (some j),v)))

private theorem commonPrivateCode {k r d ℓ : ℕ} (u : BlockExponent k (r+1))
    (cap : u.degree ≤ ℓ) (small : reducedBlock d (⇑u)) :
    ∃ c : PrivateRemainderRows k r d ℓ, ∀ i j, decodeBlock (c i) j = u (i,j) := by
  have coord (i : Blocks k r) : u i ≤ ℓ := by
    have cap' := cap
    rw [Finsupp.degree_eq_sum] at cap'
    exact (single_le_sum (f:=fun a => u a) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans cap'
  choose c eq using fun i => blockCode (v:=fun j => u (i,j)) (fun j => coord (i,j)) (small i)
  exact ⟨c,fun i j => congrFun (eq i) j⟩

private theorem remainderReduced {Y : Type} {k r d ℓ h D : ℕ}
    {m : Fin k → BlockExponent k (r+1)} (localLead : ∀ i, inPrivateBlock i (m i) ∧ (m i).degree ≤ d)
    {R : PrivatePolynomial Y (Blocks k r)}
    (bound : ColumnBounds h D (fun v => v.degree ≤ ℓ ∧ avoidsLeading (fun j => m j) v) R)
    {u : BlockExponent k (r+1)} (hu : u ∈ R.support) :
    u.degree ≤ ℓ ∧ reducedBlock d (⇑u) := by
  obtain ⟨cap,standard⟩ := bound.2 u hu
  refine ⟨cap,avoidsLeading_reducedBlock ?_ standard⟩
  intro i j
  refine ⟨?_,(localLead i).1 j⟩
  apply le_trans _ (localLead i).2
  rw [Finsupp.degree_eq_sum]
  exact single_le_sum (f:=fun a => m i a) (fun _ _ => Nat.zero_le _) (mem_univ j)

theorem grlexPrivateSupportUnionCard {Y I : Type} [Fintype I] {k r d ℓ h D : ℕ}
    {m : Fin k → BlockExponent k (r+1)} (localLead : ∀ i, inPrivateBlock i (m i) ∧ (m i).degree ≤ d)
    (R : I → PrivatePolynomial Y (Blocks k r))
    (bound : ∀ i, ColumnBounds h D (fun v => v.degree ≤ ℓ ∧ avoidsLeading (fun j => m j) v) (R i)) :
    (grlexPrivateSupportUnion R).card ≤ Fintype.card (PrivateRemainderRows k r d ℓ) := by
  have code (u : grlexPrivateSupportUnion R) :
      ∃ c : PrivateRemainderRows k r d ℓ, ∀ i j, decodeBlock (c i) j = u.val (i,j) := by
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp u.property
    obtain ⟨cap,small⟩ := remainderReduced localLead (bound i) hi
    exact commonPrivateCode (k:=k) (r:=r) (d:=d) (ℓ:=ℓ) u.val cap small
  choose c eq using code
  rw [← Fintype.card_coe]
  apply Fintype.card_le_of_injective c
  intro u v equality
  apply Subtype.ext
  ext j
  rcases j with ⟨i,j⟩
  rw [← eq u i j,← eq v i j,equality]

theorem grlexExpandedSupportUnionCard {Y I : Type} [Fintype Y] [Fintype I] {k r d ℓ h D : ℕ}
    {m : Fin k → BlockExponent k (r+1)} (localLead : ∀ i, inPrivateBlock i (m i) ∧ (m i).degree ≤ d)
    (R : I → PrivatePolynomial Y (Blocks k r))
    (bound : ∀ i, ColumnBounds h D (fun v => v.degree ≤ ℓ ∧ avoidsLeading (fun j => m j) v) (R i)) :
    (grlexExpandedSupportUnion R).card ≤ Fintype.card (FirstMinorRows Y k r d ℓ D) := by
  have code (u : grlexExpandedSupportUnion R) :
      ∃ c : FirstMinorRows Y k r d ℓ D, (∀ j, (c.1 j).val = u.val.1 j) ∧
        ∀ i j, decodeBlock (c.2 i) j = u.val.2 (i,j) := by
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp u.property
    obtain ⟨v,hv,ha⟩ := mem_biUnion.mp hi
    obtain ⟨a,hs,eq⟩ := mem_image.mp ha
    obtain ⟨cap,small⟩ := remainderReduced localLead (bound i) hv
    obtain ⟨c,hc⟩ := commonPrivateCode v cap small
    have size := ((bound i).1 v a hs).2
    rw [Finsupp.degree_eq_sum,Fintype.sum_option] at size
    have slow (j : Y) : a (some j) ≤ D := by
      have part := single_le_sum (f:=fun i => a (some i)) (fun _ _ => Nat.zero_le _) (mem_univ j)
      omega
    refine ⟨(fun j => ⟨a (some j),Nat.lt_succ_of_le (slow j)⟩,c),?_⟩
    rw [← eq]
    exact ⟨fun _ => rfl,hc⟩
  choose c eq using code
  rw [← Fintype.card_coe]
  apply Fintype.card_le_of_injective c
  intro u v equality
  apply Subtype.ext
  apply Prod.ext
  · funext j
    rw [← (eq u).1 j,← (eq v).1 j,equality]
  · ext j
    rcases j with ⟨i,j⟩
    rw [← (eq u).2 i j,← (eq v).2 i j,equality]

set_option maxHeartbeats 1500000 in
/-- Combine both cleared remainders and their individual quotients by the
same signed minors. The resulting identity is an equality in the free ring. -/
theorem signedGrlexColumnIdentity {A R I J L : Type} [CommRing A] [CommRing R] [IsDomain R]
    [Fintype I] [Fintype J] [Fintype L] (κ : R →+* A)
    (M : Matrix J I R) (more : Fintype.card J < Fintype.card I)
    (D : A) (input : I → A) (row : J → A) (E : L → A) (Q : I → L → A)
    (ind : ∀ c : I → R, (∑ i, κ (c i)*input i) = 0 → ∀ i, c i = 0)
    (identity : ∀ i, D*input i = (∑ j, κ (M j i)*row j) + ∑ j, Q i j*E j) :
    ∃ (t : ℕ) (rows : Fin t ↪ J) (cols : Fin (t+1) ↪ I),
      let c := descentCofactor M rows cols
      let P := ∑ i, κ (c i)*input (cols i)
      P ≠ 0 ∧ D*P = ∑ j, (∑ i, κ (c i)*Q (cols i) j)*E j := by
  obtain ⟨t,rows,cols,nz,depends⟩ := signedMinorDependence M more
  let c := descentCofactor M rows cols
  refine ⟨t,rows,cols,?_,?_⟩
  · intro zero
    let a (i : I) := ∑ j : Fin (t+1), if cols j=i then c j else 0
    have evaluation : (∑ i, κ (a i)*input i) = ∑ j, κ (c j)*input (cols j) := by
      simp only [a,map_sum,sum_mul,apply_ite,map_zero,ite_mul,zero_mul]
      rw [sum_comm]
      apply sum_congr rfl
      intro j _
      rw [sum_eq_single_of_mem (cols j) (mem_univ (cols j))]
      · simp
      · intro i _ ne
        simp [Ne.symm ne]
    have vanish := ind a (evaluation.trans zero) (cols (Fin.last t))
    apply nz
    simpa [a,cols.injective.eq_iff] using vanish
  · have cancel : (∑ j : J, ∑ i : Fin (t+1), κ (c i) * (κ (M j (cols i))*row j)) = 0 := by
      apply sum_eq_zero
      intro j _
      simp_rw [← mul_assoc,← map_mul]
      rw [← sum_mul,← map_sum,depends j,map_zero,zero_mul]
    change D*(∑ i : Fin (t+1), κ (c i)*input (cols i)) =
      ∑ j, (∑ i : Fin (t+1), κ (c i)*Q (cols i) j)*E j
    rw [Finset.mul_sum]
    simp_rw [mul_left_comm D,identity,mul_add,Finset.mul_sum]
    rw [sum_add_distrib,sum_comm (f:=fun i j => κ (c i)*(κ (M j (cols i))*row j)),cancel,zero_add]
    rw [sum_comm]
    simp only [sum_mul,mul_assoc]

end
end I4Contacto
