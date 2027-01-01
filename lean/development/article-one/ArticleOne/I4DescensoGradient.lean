import ArticleOne.I4DescensoWords
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
namespace I4Descenso
open Finset MvPolynomial
open scoped Classical
noncomputable section
variable {I : Type} {N : ℕ}

theorem txFormula (s : Slots N) (v : Fin N → I) (x : ℕ) (jp : PS) (plus : I → PS) :
    Tx x jp plus (word s v) =
      ∑ t ∈ s.powerset, PowerSeries.coeff x (jp * ∏ k ∈ t, plus (v k)) • word (s \ t) v := by
  let f := PowerSeries.C.comp (MvPolynomial.C : ℚ →+* MP I)
  let g := fun i => liftSeries I (plus i) + PowerSeries.C (MvPolynomial.X i)
  change PowerSeries.coeff x (liftSeries I jp * MvPolynomial.eval₂Hom f g (word s v)) = _
  rw [word,map_prod]
  simp only [MvPolynomial.eval₂Hom_X',g]
  rw [prod_add,mul_sum,map_sum]
  refine sum_congr rfl fun t _ => ?_
  rw [← map_prod,← map_prod,← mul_assoc,← map_mul,liftCoeff,smul_eq_C_mul]
  rfl

theorem homogeneousWord (s : Slots N) (v : Fin N → I) : (word s v).IsHomogeneous s.card := by
  simpa [word] using IsHomogeneous.prod s (fun k => X (v k) : Fin N → MP I)
    (fun _ => 1) (fun k _ => isHomogeneous_X ℚ (v k))

theorem derivativeWord (s : Slots N) (v : Fin N → I) (i : I) :
    pderiv i (word s v) = ∑ k ∈ s, if v k = i then word (s.erase k) v else 0 := by
  induction s using Finset.induction_on with
  | empty => simp [word]
  | @insert k s hk ih =>
    have e : word (insert k s) v = X (v k)*word s v := prod_insert hk
    rw [e,Derivation.leibniz,ih,sum_insert hk,erase_insert hk,smul_eq_mul,smul_eq_mul,mul_sum,add_comm]
    congr 1
    · by_cases eq : v k = i
      · simp [eq]
      · simp [pderiv_X_of_ne eq,eq]
    refine sum_congr rfl fun j hj => ?_
    have ne := ne_of_mem_of_not_mem hj hk
    rw [erase_insert_of_ne ne.symm]
    simp [word,prod_insert,show k ∉ s.erase j by simp [hk]]

variable [Fintype I]

def gradient (r : I → ℚ) (P : MP I) := ∑ i, r i • pderiv i P

theorem gradientWord (s : Slots N) (v : Fin N → I) (r : I → ℚ) :
    gradient r (word s v) = ∑ k ∈ s, r (v k) • word (s.erase k) v := by
  simp only [gradient,derivativeWord,Finset.smul_sum]
  rw [sum_comm]
  simp [smul_ite]

theorem topWord (s : Slots N) (v : Fin N → I) (x d : ℕ) (jp : PS) (plus : I → PS)
    (bound : s.card ≤ d+1) (zero : PowerSeries.coeff x jp = 0) :
    (Tx x jp plus (word s v)).totalDegree ≤ d ∧
    homogeneousComponent d (Tx x jp plus (word s v)) =
      gradient (fun i => PowerSeries.coeff x (jp * plus i))
        (homogeneousComponent (d+1) (word s v)) := by
  rw [txFormula]
  constructor
  · apply totalDegree_finsetSum_le
    intro t ht
    by_cases empty : t = ∅
    · simp [empty,zero]
    apply (totalDegree_smul_le _ _).trans
    have le : (word (s \ t) v).totalDegree ≤ (s \ t).card := by
      simpa [word] using totalDegree_finsetProd (s \ t) (fun k => X (v k) : Fin N → MP I)
    rw [card_sdiff_of_subset (mem_powerset.mp ht)] at le
    have := card_pos.mpr (nonempty_iff_ne_empty.mpr empty)
    omega
  rw [map_sum,homogeneousComponent_of_mem (homogeneousWord s v)]
  let F := fun t : Slots N => PowerSeries.coeff x (jp * ∏ k ∈ t, plus (v k)) •
    homogeneousComponent d (word (s \ t) v)
  simp only [map_smul]
  have eval (t : Slots N) (ht : t ∈ s.powerset) (ne : t.card ≠ 1 ∨ s.card ≠ d+1) : F t = 0 := by
    by_cases empty : t = ∅
    · simp [F,empty,zero]
    have pos := card_pos.mpr (nonempty_iff_ne_empty.mpr empty)
    have sub := card_le_card (mem_powerset.mp ht)
    have h : d ≠ (s \ t).card := by rw [card_sdiff_of_subset (mem_powerset.mp ht)]; omega
    unfold F
    rw [homogeneousComponent_of_mem (homogeneousWord _ _)]
    simp [h]
  split
  · next eq =>
    rw [gradientWord]
    let sing : Fin N → Slots N := fun k => {k}
    have sub : s.image sing ⊆ s.powerset := by
      intro t ht
      obtain ⟨k,hk,rfl⟩ := mem_image.mp ht
      exact mem_powerset.mpr (singleton_subset_iff.mpr hk)
    change ∑ t ∈ s.powerset, F t = _
    rw [← sum_subset sub (fun t ht no => eval t ht (Or.inl (by
      intro one
      obtain ⟨k,rfl⟩ := card_eq_one.mp one
      exact no (mem_image.mpr ⟨k,singleton_subset_iff.mp (mem_powerset.mp ht),rfl⟩))))]
    rw [sum_image (by intro i _ j _ e; simpa [sing] using e)]
    refine sum_congr rfl fun k hk => ?_
    have e : (s.erase k).card = d := by rw [card_erase_of_mem hk,← eq]; simp
    simp only [F,sing,sdiff_singleton_eq_erase,prod_singleton]
    rw [homogeneousComponent_of_mem (homogeneousWord _ _),e]
    simp
  · next ne =>
    change ∑ t ∈ s.powerset, F t = _
    rw [sum_eq_zero (fun t ht => eval t ht (Or.inr (Ne.symm ne)))]
    simp [gradient]

theorem gradSum {J : Type} (A : Finset J) (c : J → ℚ) (P : J → MP I) (r : I → ℚ) :
    gradient r (∑ j ∈ A, c j • P j) = ∑ j ∈ A, c j • gradient r (P j) := by
  simp only [gradient,map_sum,Finset.smul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
  rw [(pderiv i).map_smul]
  exact smul_comm _ _ _

variable [Nonempty I]
theorem gradientFormula (P : MP I) (x d : ℕ) (jp : PS) (plus : I → PS)
    (bound : P.totalDegree ≤ d+1) (zero : PowerSeries.coeff x jp = 0) :
    (Tx x jp plus P).totalDegree ≤ d ∧
    homogeneousComponent d (Tx x jp plus P) =
      gradient (fun i => PowerSeries.coeff x (jp * plus i)) (homogeneousComponent (d+1) P) := by
  obtain ⟨s,v,sub,rep⟩ := words (Function.Embedding.refl (Fin (d+1))) P bound
  have step (a) := topWord (s a) (v a) x d jp plus
    ((card_le_card (sub a)).trans (by simp)) zero
  generalize eq : P.support = A at rep
  let c := fun a => P.coeff a
  let W := fun a => word (s a) (v a)
  have gen : ∀ R : MP I, R = ∑ a ∈ A, c a • W a →
      (Tx x jp plus R).totalDegree ≤ d ∧
      homogeneousComponent d (Tx x jp plus R) =
        gradient (fun i => PowerSeries.coeff x (jp * plus i)) (homogeneousComponent (d+1) R) := by
    rintro _ rfl
    rw [txSum]
    constructor
    · exact totalDegree_finsetSum_le fun i _ => (totalDegree_smul_le _ _).trans (step i).1
    simp only [map_sum,map_smul]
    rw [gradSum]
    exact sum_congr rfl fun a _ => congrArg (c a • ·) (step a).2
  exact gen P rep

theorem detect (P : MP I) (x d : ℕ) (jp : PS) (plus : I → PS)
    (bound : P.totalDegree = d+1) (zero : PowerSeries.coeff x jp = 0)
    (active : gradient (fun i => PowerSeries.coeff x (jp * plus i))
      (homogeneousComponent (d+1) P) ≠ 0) :
    Tx x jp plus P ≠ 0 ∧ (Tx x jp plus P).totalDegree = d := by
  obtain ⟨le,e⟩ := gradientFormula P x d jp plus bound.le zero
  rw [← e] at active
  exact ⟨fun h => active (by rw [h,map_zero]),le.antisymm
    (le_of_not_gt fun h => active (homogeneousComponent_eq_zero _ _ h))⟩
end
end I4Descenso
