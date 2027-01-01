import ArticleOne.I4ContactoAngleFejerMean
open Real Finset
open scoped Classical
namespace I4Contacto.Angles
noncomputable section

def replicatedRays {ι : Type} (r : ℕ) (R : ι → ℕ) : ι × Fin r → ℕ :=
  fun i => R i.1

def rayWeight {ι : Type} [Fintype ι] (m r : ℕ) (R : ι → ℕ) (θ t : ℝ) :=
  fejerProduct m (replicatedRays r R) (t*θ)

def rayCount {ι : Type} {m r : ℕ} (a : (ι × Fin r) → Fin m) (i : ι) : ℕ :=
  ∑ j : Fin r, (a (i,j)).val

theorem rayCount_lt {ι : Type} {m r : ℕ} (hm : 0 < m) (hr : 0 < r)
    (a : (ι × Fin r) → Fin m) (i : ι) : rayCount a i < r*m := by
  calc
    _ ≤ ∑ j : Fin r, (m-1) := sum_le_sum (fun j _ => Nat.le_sub_one_of_lt (a (i,j)).isLt)
    _ = r*(m-1) := by simp
    _ < _ := Nat.mul_lt_mul_of_pos_left (by omega) hr

theorem rayFrequency {ι : Type} [Fintype ι] {m r : ℕ} (R : ι → ℕ)
    (a : (ι × Fin r) → Fin m) :
    productFrequency (replicatedRays r R) a = ∑ i, (rayCount a i:ℤ)*R i := by
  rw [productFrequency,Fintype.sum_prod_type]
  simp only [replicatedRays,rayCount,Nat.cast_sum,Finset.sum_mul]

theorem rayWeight_formula {ι : Type} [Fintype ι] (m r : ℕ) (R : ι → ℕ) (θ t : ℝ) :
    rayWeight m r R θ t = ∏ i, (fejer m (t*θ*R i))^r := by
  rw [rayWeight,fejerProduct,Fintype.prod_prod_type]
  simp [replicatedRays]

theorem rayWeight_gap {ι : Type} [Fintype ι] {m r : ℕ} (hm : 0 < m)
    (R : ι → ℕ) (θ t : ℝ) {τ : ℝ} (pτ : 0 < τ)
    (bad : ∃ i, τ ≤ circleDistance (t*θ*R i)) :
    rayWeight m r R θ t ≤ (1/(2*(m:ℝ)*τ))^(2*r) := by
  obtain ⟨i,hi⟩ := bad
  rw [rayWeight_formula,← prod_erase_mul _ _ (mem_univ i),pow_mul]
  have o : (∏ j ∈ (univ : Finset ι).erase i, (fejer m (t*θ*R j))^r) ≤ 1 :=
    prod_le_one₀ (fun _ _ => pow_nonneg (fejer_nonneg _ _) _) (fun _ _ =>
      (pow_le_pow_left₀ (fejer_nonneg _ _) (fejer_unit hm _) _).trans_eq (one_pow _))
  exact (mul_le_of_le_one_left (pow_nonneg (fejer_nonneg _ _) _) o).trans
    (pow_le_pow_left₀ (fejer_nonneg _ _) (fejer_gap hm pτ hi) _)

theorem rayWeight_mass {ι : Type} [Fintype ι] {m r n : ℕ} (hm : 0 < m) (hr : 0 < r) (hn : 0 < n)
    (R : ι → ℕ) (θ : ℝ) :
    ((r*m:ℕ):ℝ)⁻¹ ^ Fintype.card ι ≤
      1/n + 2*forwardRealMean n (fun l => rayWeight m r R θ l) := by
  let key (a : (ι × Fin r) → Fin m) (i : ι) : Fin (r*m) :=
    ⟨rayCount a i,rayCount_lt hm hr a i⟩
  let : Nonempty (ι → Fin (r*m)) := ⟨fun _ => ⟨0,Nat.mul_pos hr hm⟩⟩
  have coll (a b) (e : key a = key b) :
      productFrequency (replicatedRays r R) a = productFrequency (replicatedRays r R) b := by
    rw [rayFrequency,rayFrequency]
    apply sum_congr rfl
    intro i _
    have eq := congrArg (fun k : ι → Fin (r*m) => (k i).val) e
    change rayCount a i = rayCount b i at eq
    rw [eq]
  have mass := fejerMass hm hn (replicatedRays r R) θ key coll
  have mean := pairMean_upper hn (fun l => rayWeight m r R θ l)
    (fun l => fejerProduct_nonneg _ _ _) (fun l => by
      simp only [rayWeight,fejerProduct,Int.cast_neg,neg_mul,fejer_neg])
  have zero : rayWeight m r R θ 0 = 1 := by simp [rayWeight,fejerProduct,fejer_zero hm]
  rw [Int.cast_zero,zero,one_div] at mean
  have m' : ((r*m:ℕ):ℝ)⁻¹ ^ Fintype.card ι ≤
      pairMean (fun a b : Fin n => rayWeight m r R θ (((a.val:ℤ)-b.val):ℤ)) := by
    simpa only [Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,inv_pow,Int.cast_sub,Int.cast_natCast,
      rayWeight] using mass
  simpa only [one_div,Int.cast_natCast] using m'.trans mean
