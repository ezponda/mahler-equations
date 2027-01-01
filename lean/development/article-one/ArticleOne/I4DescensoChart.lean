import ArticleOne.I4DescensoOther
namespace I4Descenso
open NumberField Real Finset
open PowerSeries (coeff)
noncomputable section
variable {K : Type*} [Field K] [NumberField K] {Z A : PS} {x w d k : ℕ} {Λ : ℝ}

abbrev Place (K : Type*) [Field K] [NumberField K] := InfinitePlace K ⊕ FinitePlace K

def mag (v : Place K) (a : K) : ℝ := v.elim (fun u => u a) (fun u => u a)
def readAt (v : Place K) (a : K) (Z : PS) : ℝ :=
  v.elim (fun u => ‖valueAt (u.embedding a) Z‖)
    (fun u => ‖valueAt (FinitePlace.embedding u.maximalIdeal a) Z‖)

theorem mag_pos (v : Place K) {a : K} (ne : a ≠ 0) : 0 < mag v a := by
  cases v with
  | inl u => exact (norm_pos_iff.mpr ((map_ne_zero u.embedding).mpr ne)).trans_eq (InfinitePlace.norm_embedding_eq _ _)
  | inr u => exact map_pos_of_ne_zero u ne

/-- Bounds at every infinite place and only the contracting finite places. -/
def ContractingLocal (α : K) (Z A : PS) (B : ℝ) (k : ℕ) : Prop :=
  ∀ n : ℕ,
    (∀ v : InfinitePlace K, v ((coeff n Z:ℚ):K) + v ((coeff n A:ℚ):K) ≤ B*(1+n:ℝ)^k) ∧
    (∀ v : FinitePlace K, v α < 1 →
      v ((coeff n Z:ℚ):K) + v ((coeff n A:ℚ):K) ≤ B*(1+n:ℝ)^k)

theorem PrefixWindow.chart (h : PrefixWindow Z A x w d k Λ) {α : K} (ne : α ≠ 0)
    (v : Place K) (lt : mag v α < 1) (T : ℝ) (tp : 0 ≤ T) (cap : tailFactor (mag v α) k ≤ T)
    (z : ℕ → ℤ) (clear : ∀ n < x-w, (z n:ℚ) = d*coeff n Z)
    (bounds : ContractingLocal α Z A (exp Λ) k)
    (small : readAt v α Z ≤ mag v α^(x+w)) :
    mag v (commonPrefix α⁻¹ z x w) ≤ exp (tailExponent k T*Λ)*(mag v α)^(w/2) ∧
    (commonPrefix α⁻¹ z x w = 0 →
      readAt v α A ≤ exp (tailExponent k T*Λ)*(mag v α)^w) := by
  have rp := mag_pos v ne
  obtain ⟨a,b⟩ := h.major tp cap rp.le
  suffices raw : mag v (commonPrefix α⁻¹ z x w) ≤ d*(tailCost x w k Λ (mag v α) +
      tailCost x w k Λ (mag v α))*(mag v α)^(w/2) ∧
      (commonPrefix α⁻¹ z x w = 0 → readAt v α A ≤ tailCost x w k Λ (mag v α)*(mag v α)^w) from
    ⟨raw.1.trans (mul_le_mul_of_nonneg_right b (pow_nonneg rp.le _)),
      fun eq => (raw.2 eq).trans (mul_le_mul_of_nonneg_right a (pow_nonneg rp.le _))⟩
  cases v with
  | inl u =>
    have eq (a : K) : mag (.inl u) a = ‖u.embedding a‖ := (InfinitePlace.norm_embedding_eq _ _).symm
    simp only [eq] at lt rp small ⊢
    apply localPrefixWindow u.embedding α ne rp lt h z clear _ small
    intro n
    simpa only [← map_ratCast u.embedding,InfinitePlace.norm_embedding_eq] using (bounds n).1 u
  | inr u =>
    let φ := FinitePlace.embedding (K := K) u.maximalIdeal
    have eq (a : K) : mag (.inr u) a = ‖φ a‖ := by
      change u a = _
      exact (congrArg (fun w : FinitePlace K => w a) (FinitePlace.mk_maximalIdeal u)).symm
    simp only [eq] at lt rp small ⊢
    have contracting : u α < 1 := (eq α).trans_lt lt
    let _ := charZero_of_injective_ringHom φ.injective
    apply localPrefixWindow φ α ne rp lt h z clear _ small
    intro n
    have bd : mag (.inr u) ((coeff n Z:ℚ):K) + mag (.inr u) ((coeff n A:ℚ):K) ≤ _ :=
      (bounds n).2 u contracting
    simpa only [eq,map_ratCast] using bd
theorem Packet.chart (h : Packet K Z A x w d k Λ) {α : K} (ne : α ≠ 0)
    (v : Place K) (lt : mag v α < 1) (T : ℝ) (tp : 0 ≤ T) (cap : tailFactor (mag v α) k ≤ T)
    (z : ℕ → ℤ) (clear : ∀ n < x-w, (z n:ℚ) = d*coeff n Z)
    (small : readAt v α Z ≤ mag v α^(x+w)) :
    mag v (commonPrefix α⁻¹ z x w) ≤ exp (tailExponent k T*Λ)*(mag v α)^(w/2) ∧
    (commonPrefix α⁻¹ z x w = 0 →
      readAt v α A ≤ exp (tailExponent k T*Λ)*(mag v α)^w) :=
  h.window.chart ne v lt T tp cap z clear
    (fun n => ⟨(h.localBound n).1,fun v _ => (h.localBound n).2 v⟩) small

end
end I4Descenso
