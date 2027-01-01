import ArticleOne.BRecurrence
import ArticleOne.BBand
noncomputable section
namespace I6B
open ArticleI
open scoped Classical
variable {S : Alphabet} {D l : ℕ}

def generated (S : Alphabet) (m : ℕ) := ∃ v : S → ℕ, dil v = m

theorem generated_mul {m : ℕ} (h : generated S m) (g : S) (k : ℕ) :
    generated S (m*g.val^k) := by
  obtain ⟨v,rfl⟩ := h
  refine ⟨fun i => v i + if i = g then k else 0,?_⟩
  simp only [dil,pow_add,Finset.prod_mul_distrib]
  congr 1
  rw [Finset.prod_eq_single g]
  · simp
  · intro i _ ne; simp [ne]
  · simp

theorem lift_delta (m G : ℕ) (u : ℕ → K) :
    liftSeq m (delta D l G u) = ∑ k ∈ Finset.range (D+1+1),
      diffCoeff D k • liftSeq (m*G^(l*(D+1-k))) u := by
  funext n
  simp only [Finset.sum_apply,Pi.smul_apply,← lift_mul]
  by_cases h : m ∣ n <;> simp [liftSeq,h,delta]

theorem chain_reduce {E : Type} [AddCommGroup E] [Module K E]
    (L : (ℕ → K) →ₗ[K] E) (u : ℕ → K) (hs : Bases S) (hl : 0 < l)
    (t : List S) (m : ℕ) (pm : generated S m)
    (kill : ∀ j, generated S j → m < j → j ≤ m * factor D l t → L (liftSeq j u) = 0) :
    L (liftSeq m (chain D l u t)) = L (liftSeq m u) := by
  induction t generalizing m with
  | nil => rfl
  | cons g t ih =>
    have hm : 0 < m := by obtain ⟨v,rfl⟩ := pm; exact dil_pos hs v
    have hg := hs.gt g
    have F : factor D l (g::t) = g.val^(l*(D+1)) * factor D l t := rfl
    have bound (k : ℕ) : (m*g.val^(l*(D+1-k))) * factor D l t ≤ m * factor D l (g::t) := by
      rw [F,← mul_assoc]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left _ (Nat.sub_le _ _))))
    rw [chain,lift_delta,map_sum,Finset.sum_range_succ]
    have z : ∀ k ∈ Finset.range (D+1),
        L (diffCoeff D k • liftSeq (m*g.val^(l*(D+1-k))) (chain D l u t)) = 0 := by
      intro k hk
      have pk := generated_mul pm g (l*(D+1-k))
      have lt : m < m*g.val^(l*(D+1-k)) := lt_mul_of_one_lt_right hm
        (one_lt_pow₀ hg (Nat.mul_pos hl (Nat.sub_pos_of_lt (Finset.mem_range.mp hk))).ne')
      rw [map_zsmul,ih _ pk (fun j pj hj bj => kill j pj (lt.trans hj) (bj.trans (bound k)))]
      have pos : 0 < factor D l t := by
        apply List.prod_pos
        intro x hx
        obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
        exact pow_pos (Nat.zero_lt_of_lt (hs.gt i)) _
      rw [kill _ pk lt ((Nat.le_mul_of_pos_right _ pos).trans (bound k)),smul_zero]
    rw [Finset.sum_eq_zero z,zero_add]
    simp only [diffCoeff,Nat.sub_self,pow_zero,Nat.choose_self,Nat.cast_one,
      one_smul,mul_zero,mul_one]
    apply ih m pm
    intro j pj hj bj
    apply kill j pj hj
    exact bj.trans (by simpa using bound (D+1))

def dilClass (u : ℕ → K) (j : ℕ) := periods.mkQ (liftSeq j u)

theorem reduce_band (hs : Bases S) (hl : 0 < l) (t : List S)
    (u : ℕ → K) (p : Periodic (chain D l u t)) (N m : ℕ) (pm : generated S m)
    (small : m < N) :
    dilClass u m ∈ Submodule.span K (dilClass u ''
      {j | generated S j ∧ N ≤ j ∧ j < factor D l t * N}) := by
  have pos : 0 < factor D l t := by
    apply List.prod_pos
    intro x hx
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    exact pow_pos (Nat.zero_lt_of_lt (hs.gt i)) _
  apply band_span _ _ _ _ _ pos m pm (small.trans_le (Nat.le_mul_of_pos_left _ pos))
  intro i pi _
  let U := Submodule.span K (dilClass u '' {j | generated S j ∧ i < j ∧ j ≤ factor D l t * i})
  let L := U.mkQ.comp periods.mkQ
  have eq := chain_reduce (D := D) L u hs hl t i pi (by
    intro j pj lt le
    apply (Submodule.Quotient.mk_eq_zero U).mpr
    exact Submodule.subset_span ⟨j,⟨pj,lt,by rwa [mul_comm]⟩,rfl⟩)
  apply (Submodule.Quotient.mk_eq_zero U).mp
  change L (liftSeq i u) = 0
  rw [← eq]
  have hi : 0 < i := by obtain ⟨v,rfl⟩ := pi; exact dil_pos hs v
  obtain ⟨T,ht,h⟩ := p
  have Z : periods.mkQ (liftSeq i (chain D l u t)) = 0 :=
    (Submodule.Quotient.mk_eq_zero periods).mpr ⟨i*T,Nat.mul_pos hi ht,lift_period hi h⟩
  rw [show L = U.mkQ.comp periods.mkQ from rfl,LinearMap.comp_apply,Z,map_zero]
end I6B
