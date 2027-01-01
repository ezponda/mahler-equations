import ArticleOne.I4DescensoPolyCost
namespace I4Descenso
open Finset MvPolynomial
open scoped Classical
noncomputable section
variable {I : Type} {D X d B C e H x : ℕ}

theorem filteredWord {Y : I → PS} {jp : PS} (filt : Through X 1 H jp)
    (series : ∀ i, Through X d B (Y i)) (db : d ≤ B) (s : Slots D) (v : Fin D → I) :
    Through X (d^D) ((X+1)*(H*((X+1)*B)^D)) (jp * ∏ j ∈ s, Y (v j)) := by
  have card : s.card ≤ D := by simpa using card_le_univ s
  have pad := Through.pad (Through.prod s _ (fun j _ => series (v j))) card
    (db.trans (Nat.le_mul_of_pos_left B (Nat.succ_pos X)))
  simpa only [one_mul] using filt.mul pad

theorem txOne {Y : I → PS} {jp : PS} (filt : Through X 1 H jp)
    (series : ∀ i, Through X d B (Y i)) (db : d ≤ B) (s : Slots D) (v : Fin D → I)
    (hx : x ≤ X) :
    PolyCost (d^D) (2^D*((X+1)*(H*((X+1)*B)^D))) (Tx x jp Y (word s v)) := by
  intro a
  rw [txFormula,coeff_sum]
  apply Cost.weaken (Cost.sum _ _ (B := (X+1)*(H*((X+1)*B)^D)) ?_)
  · rw [card_powerset]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by simpa using card_le_univ s))
  intro t _
  rw [coeff_smul,smul_eq_mul]
  simpa only [mul_one] using (filteredWord filt series db t v x hx).mul (wordCost (s \ t) v a)

variable [Fintype I] [Nonempty I]
theorem txCost {Y : I → PS} {jp : PS} (filt : Through X 1 H jp)
    (series : ∀ i, Through X d B (Y i)) (db : d ≤ B)
    {P : MP I} (cost : PolyCost e C P) (deg : P.totalDegree ≤ D) (hx : x ≤ X) :
    PolyCost (e*d^D) ((D+1)^Fintype.card I*(C*(2^D*((X+1)*(H*((X+1)*B)^D)))))
      (Tx x jp Y P) := by
  obtain ⟨s,v,_,eq⟩ := words (Function.Embedding.refl (Fin D)) P deg
  intro a
  rw [eq,txSum,coeff_sum]
  refine Cost.weaken (Cost.sum _ _ (B := C*(2^D*((X+1)*(H*((X+1)*B)^D)))) ?_)
    (Nat.mul_le_mul_right _ (cardSupport P deg))
  intro j _
  rw [coeff_smul,smul_eq_mul]
  exact (cost j).mul (txOne filt series db (s j) (v j) hx a)

theorem evalCost {Y : I → PS} {jp : PS} (filt : Through X 1 H jp)
    (series : ∀ i, Through X d B (Y i)) (db : d ≤ B)
    {P : MP I} (cost : PolyCost e C P) (deg : P.totalDegree ≤ D) :
    Through X (e*d^D) ((D+1)^Fintype.card I*(C*((X+1)*(H*((X+1)*B)^D))))
      (jp * MvPolynomial.aeval Y P) := by
  obtain ⟨s,v,_,eq⟩ := words (Function.Embedding.refl (Fin D)) P deg
  intro n hn
  rw [eq,map_sum,mul_sum,map_sum]
  refine Cost.weaken (Cost.sum _ _ (B := C*((X+1)*(H*((X+1)*B)^D))) ?_)
    (Nat.mul_le_mul_right _ (cardSupport P deg))
  intro j _
  rw [map_smul,word,map_prod,mul_smul_comm,map_smul,smul_eq_mul]
  simp only [aeval_X]
  exact (cost j).mul (filteredWord filt series db (s j) (v j) n hn)
end
end I4Descenso
