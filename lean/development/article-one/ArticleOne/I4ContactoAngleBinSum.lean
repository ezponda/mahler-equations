import ArticleOne.I4ContactoAngleBoundaryBins
open Real MeasureTheory Set Finset
open scoped ENNReal Classical
namespace I4Contacto.Angles
noncomputable section

def legBin (R l : ℝ) := ⌊log (R/l)/log 2⌋₊

lemma legBinBounds {R l : ℝ} (p : 0 < l) (q : l ≤ R) :
    mesh R (legBin R l)/2 ≤ l ∧ l ≤ mesh R (legBin R l) := by
  let k := legBin R l
  have pR := p.trans_le q
  have log2 := log_pos (by norm_num : (1:ℝ)<2)
  have pl : 0 ≤ log (R/l)/log 2 := div_nonneg
    (log_nonneg ((le_div_iff₀ p).mpr (by simpa using q))) log2.le
  have a := (le_div_iff₀ log2).mp (Nat.floor_le pl)
  have b := (div_lt_iff₀ log2).mp (Nat.lt_floor_add_one (log (R/l)/log 2))
  have a' := exp_le_exp.mpr a
  change exp ((k:ℝ)*log 2) ≤ exp (log (R/l)) at a'
  rw [exp_nat_mul,exp_log (by norm_num : (0:ℝ)<2),exp_log (by positivity)] at a'
  have b' := exp_lt_exp.mpr b
  change exp (((k:ℝ)+1)*log 2) > exp (log (R/l)) at b'
  rw [add_mul,one_mul,exp_add,exp_nat_mul,exp_log (by norm_num : (0:ℝ)<2),
    exp_log (by positivity)] at b'
  change R/(2:ℝ)^k/2 ≤ l ∧ l ≤ R/(2:ℝ)^k
  rw [div_div,(div_le_iff₀ (by positivity : 0 < (2:ℝ)^k*2)),(le_div_iff₀ (by positivity : 0 < (2:ℝ)^k))]
  exact ⟨by linarith [(div_lt_iff₀ p).mp b'],by linarith [(le_div_iff₀ p).mp a']⟩

theorem verticalTotal {ι : Type} (S : Finset ι) (a b l : ι → ℝ)
    {t R x y D : ℝ} (pt : 0 < t) (pR : 0 < R) (pd : 0 ≤ D)
    (bounds : ∀ i ∈ S, t ≤ l i ∧ l i ≤ R)
    (cross : ∀ i ∈ S, a i-l i ≤ x ∧ x ≤ a i)
    (reach : ∀ i ∈ S, b i-l i ≤ y+D ∧ y ≤ b i)
    (dis : (S : Set ι).PairwiseDisjoint fun i => triInterior (a i) (b i) (l i)) :
    let b := legBin R t
    (S.card:ℝ)*t ≤ 32*(D+2*R) ∧
    ∑ i ∈ S, l i ≤ 16*(D+2*R)*(b+1) := by
  dsimp only
  let N := legBin R t
  let F := fun j : ℕ => S.filter fun i => legBin R (l i)=j
  have eq : S = (range (N+1)).biUnion F := by
    ext i
    refine ⟨fun hi => mem_biUnion.mpr ⟨legBin R (l i),mem_range.mpr ?_,mem_filter.mpr ⟨hi,rfl⟩⟩,
      fun h => by obtain ⟨j,_,hj⟩ := mem_biUnion.mp h; exact (mem_filter.mp hj).1⟩
    apply Nat.lt_succ_of_le
    exact Nat.floor_mono (div_le_div_of_nonneg_right
      (log_le_log (div_pos pR (pt.trans_le (bounds i hi).1)) (div_le_div_of_nonneg_left pR.le pt (bounds i hi).1))
      (log_natCast_nonneg 2))
  have disF : ((range (N+1) : Finset ℕ) : Set ℕ).PairwiseDisjoint F := by
    intro i _ j _ h
    exact Finset.disjoint_left.mpr fun k a b => h ((mem_filter.mp a).2.symm.trans (mem_filter.mp b).2)
  have pmesh (j : ℕ) : 0 < mesh R j := by unfold mesh;positivity
  have meshcap (j : ℕ) : mesh R j ≤ R := div_le_self pR.le (one_le_pow₀ (by norm_num))
  have per (j : ℕ) (h : j < N+1) : ((F j).card:ℝ)*mesh R j ≤ 16*(D+2*R) := by
    have tmp := verticalBin (F j) a b l (pmesh j) pd
      (fun i hi => by
        obtain ⟨hi',e⟩ := mem_filter.mp hi
        have u := legBinBounds (pt.trans_le (bounds i hi').1) (bounds i hi').2
        rwa [e] at u)
      (fun i hi => cross _ (mem_filter.mp hi).1) (fun i hi => reach _ (mem_filter.mp hi).1)
      (fun _ hi _ hj e => dis (filter_subset _ _ hi) (filter_subset _ _ hj) e)
    exact tmp.trans (by linarith [meshcap j])
  have le : ∑ i ∈ S, l i ≤ 16*(D+2*R)*(N+1) := by
    rw [eq,sum_biUnion disF]
    refine (sum_le_sum (g:=fun j => 16*(D+2*R)) fun j hj => ?_).trans (by simp [mul_comm])
    have b : ∑ i ∈ F j, l i ≤ ((F j).card:ℝ)*mesh R j := by
      rw [← nsmul_eq_mul,← Finset.sum_const]
      apply sum_le_sum
      intro i hi
      obtain ⟨hi',e⟩ := mem_filter.mp hi
      have u := (legBinBounds (pt.trans_le (bounds i hi').1) (bounds i hi').2).2
      rwa [e] at u
    exact b.trans (per j (mem_range.mp hj))
  refine ⟨?_,le⟩
  have c : S.card ≤ ∑ j ∈ range (N+1), (F j).card := by rw [eq]; exact card_biUnion_le
  have g : (S.card:ℝ)*t ≤ ∑ j ∈ range (N+1), ((F j).card:ℝ)*t := by
    rw [← sum_mul,← Nat.cast_sum]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast c) pt.le
  have next : ∑ j ∈ range (N+1), ((F j).card:ℝ)*t ≤
      (16*(D+2*R)*t/R)*∑ j ∈ range (N+1), (2:ℝ)^j := by
    rw [mul_sum]
    apply sum_le_sum
    intro j hj
    have a := per j (mem_range.mp hj)
    unfold mesh at a
    have l := mul_le_mul_of_nonneg_right a ((by positivity : 0 ≤ t/R*((2:ℝ)^j)))
    have e : ((F j).card:ℝ)*(R/(2:ℝ)^j)*(t/R*(2:ℝ)^j) = ((F j).card:ℝ)*t := by
      let z := (2:ℝ)^j
      have nz : z ≠ 0 := by unfold z;positivity
      change ((F j).card:ℝ)*(R/z)*(t/R*z) = ((F j).card:ℝ)*t
      calc
        _ = (↑((F j).card):ℝ)*t*(z⁻¹*z)*(R⁻¹*R) := by simp only [div_eq_mul_inv]; ring
        _ = _ := by rw [inv_mul_cancel₀ nz,inv_mul_cancel₀ pR.ne',mul_one,mul_one]
    rw [e] at l
    exact l.trans_eq (by ring)
  have a : ∑ j ∈ range (N+1), (2:ℝ)^j ≤ (2:ℝ)^(N+1) := by
    have h := geom_sum_mul_add (1:ℝ) (N+1)
    rw [show (1:ℝ)+1=2 by norm_num,mul_one] at h
    linarith
  by_cases h : t ≤ R
  · have nt := (legBinBounds pt h).2
    have w := (le_div_iff₀ (by positivity : 0 < (2:ℝ)^N)).mp nt
    apply g.trans (next.trans _)
    apply (mul_le_mul_of_nonneg_left a (by positivity)).trans
    rw [pow_succ]
    have h : (16*(D+2*R)*t/R)*((2:ℝ)^N*2) = (32*(D+2*R)/R)*(t*(2:ℝ)^N) := by ring
    rw [h]
    exact (mul_le_mul_of_nonneg_left w (by positivity)).trans_eq (div_mul_cancel₀ _ pR.ne')
  have e : S=∅ := by
    apply Finset.not_nonempty_iff_eq_empty.mp
    rintro ⟨i,hi⟩
    exact h ((bounds i hi).1.trans (bounds i hi).2)
  rw [e,Finset.card_empty,Nat.cast_zero,zero_mul]
  positivity
