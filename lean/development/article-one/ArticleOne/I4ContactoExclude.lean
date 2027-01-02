import MahlerEquations.ArticleI.ExternalInputs
import ArticleOne.I4ContactoBlockCost
open ArticleI ArticleI.Manuscript Finset Real Filter
open scoped Classical
namespace I4Contacto.Effective
noncomputable section
variable {ι : Type} [Fintype ι] {S : Alphabet} {ε : ℝ} {β : ι → ℝ}

theorem exclude (hs : PrimeSet S) (arith : ExternalInput.MinimalTuples)
    (le : ∀ i, β i ≤ 1) (ep : 0 < ε) (room : 3*ε+∑ i, (1-β i) < 1) :
    ∃ L₀ : ℝ, ∀ (D : ι → ℕ) (d J H G : ℕ),
      (∀ i, 0 < D i) → (∀ i, (D i).primeFactors ⊆ S) →
      (∀ j : ι, ∀ Y : ℝ, D j ≤ Y → Y ≤ 2*(d:ℝ)*(J:ℝ)*H →
        L₀ ≤ Y ∧ G ≤ Y^ε ∧ ∀ i, Y^(β i) ≤ D i) →
      NoShort D (limits D d J H) G := by
  let γ := ε+∑ i, (1-β i)
  have gp : 0 < γ := add_pos_of_pos_of_nonneg ep (sum_nonneg fun i _ => sub_nonneg.mpr (le i))
  obtain ⟨L,h⟩ := eventually_atTop.1 (windowUniformBlockRatios S (Fintype.card (Option ι))
    (fun n _ => arith S hs n) γ ε gp ep)
  refine ⟨max 2 L,?_⟩
  intro D d J H G p sm bounds v cap small
  by_contra ne
  obtain ⟨T,nt,min,nz,j,jt,mx⟩ := block D v ne
  let y := signed D v
  let Y : ℝ := (y (some j)).natAbs
  have e : (y (some j)).natAbs = (v j).natAbs*D j := by simp [y,signed,Int.natAbs_mul]
  have low : D j ≤ (y (some j)).natAbs := by
    rw [e]
    exact Nat.le_mul_of_pos_left _ (Int.natAbs_pos.mpr (left_ne_zero_of_mul (nz _ jt)))
  have high : (y (some j)).natAbs ≤ 2*d*J*H := by
    have q := cap j
    rw [← Int.natCast_natAbs] at q
    have q' : (v j).natAbs ≤ 2*limits D d J H j := by exact_mod_cast q
    rw [e]
    refine (Nat.mul_le_mul_right _ q').trans ?_
    rw [mul_assoc,show 2*d*J*H=2*(d*(J*H)) by ring]
    exact Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)
  obtain ⟨large,gs,b⟩ := bounds j Y (by unfold Y; exact_mod_cast low) (by unfold Y; exact_mod_cast high)
  have one : 1 < Y := by linarith [(le_max_left 2 L).trans large]
  have r : ((value D v).natAbs:ℝ) ≤ Y^ε := by
    rw [← Int.natCast_natAbs] at small
    exact le_trans (by exact_mod_cast small : ((value D v).natAbs:ℝ) ≤ G) gs
  have cost := blockCost D v T p sm nz one.le (fun i hi => by unfold Y y; exact_mod_cast mx i hi) b le ep.le r
  have ht := h Y ((le_max_right _ _).trans large) y T (card_le_univ _) nz min cost _ jt _ nt
  have rel := windowHeightOffset (y (some j)) (y none) (nz _ nt)
  have bound : Y ≤ Y^ε * Y^(γ+ε) := by
    refine le_trans (b:=((y none).natAbs:ℝ)*bandRatioHeight (y (some j)) (y none)) (by unfold Y; exact_mod_cast rel) ?_
    exact mul_le_mul (by simpa [y,signed] using r) ht (Nat.cast_nonneg _) (by positivity)
  rw [← rpow_add (by linarith : 0 < Y)] at bound
  exact bound.not_gt (by
    calc
      _ < Y^(1:ℝ) := rpow_lt_rpow_of_exponent_lt one (by unfold γ;linarith)
      _ = Y := rpow_one _)
