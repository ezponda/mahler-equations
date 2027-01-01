import ArticleOne.I4ContactoAngleScoreDistance
import Mathlib.Data.Nat.ModEq
open Real Finset
open scoped Classical
namespace I4Contacto.Angles
noncomputable section

def distanceGrid (q : ℕ) (x : ℝ) : ℝ :=
  ∑ i : Fin q, circleDistance (x+(i.val:ℝ)/q)

theorem circleDistance_gridMod {q : ℕ} (pq : 0 < q) (x : ℝ) (i : ℕ) :
    circleDistance (x+(i:ℝ)/q) = circleDistance (x+((i%q:ℕ):ℝ)/q) := by
  have p : 0 < (q:ℝ) := Nat.cast_pos.mpr pq
  have h : ((i%q:ℕ):ℝ)+q*((i/q:ℕ):ℝ)=i := by exact_mod_cast Nat.mod_add_div i q
  have e : x+(i:ℝ)/q = (x+((i%q:ℕ):ℝ)/q)+((i/q:ℕ):ℤ) := by
    rw [Int.cast_natCast]
    field_simp [p.ne']
    linarith only [h]
  rw [e,circleDistance_period]

theorem distanceGrid_shift {q : ℕ} (pq : 0 < q) (x : ℝ) (k : ℕ) :
    distanceGrid q (x+(k:ℝ)/q) = distanceGrid q x := by
  let f (i : Fin q) : Fin q := ⟨(i.val+k)%q,Nat.mod_lt _ pq⟩
  have injective : Function.Injective f := by
    intro i j e
    have m : i.val+k ≡ j.val+k [MOD q] := congrArg Fin.val e
    have n := Nat.ModEq.add_right_cancel (by rfl : k ≡ k [MOD q]) m
    apply Fin.ext
    have z : i.val % q = j.val%q := n
    simpa only [Nat.mod_eq_of_lt i.isLt,Nat.mod_eq_of_lt j.isLt] using z
  let e := Equiv.ofBijective f (Finite.injective_iff_bijective.mp injective)
  unfold distanceGrid
  calc
    _ = ∑ i : Fin q, circleDistance (x+((f i).val:ℝ)/q) := by
      apply sum_congr rfl
      intro i _
      rw [show (x+(k:ℝ)/q)+(i.val:ℝ)/q = x+((i.val+k:ℕ):ℝ)/q by push_cast;ring,
        circleDistance_gridMod pq]
    _ = _ := Equiv.sum_comp e (fun i : Fin q => circleDistance (x+(i.val:ℝ)/q))

theorem distanceGrid_rational {q p : ℕ} (pq : 0 < q) (cop : Nat.Coprime p q) (x : ℝ) :
    (∑ i : Fin q, circleDistance (x+(i.val:ℝ)*(p/(q:ℝ)))) = distanceGrid q x := by
  let f (i : Fin q) : Fin q := ⟨(i.val*p)%q,Nat.mod_lt _ pq⟩
  have injective : Function.Injective f := by
    intro i j e
    have m : i.val*p ≡ j.val*p [MOD q] := congrArg Fin.val e
    have n := Nat.ModEq.cancel_right_of_coprime cop.symm m
    apply Fin.ext
    have z : i.val % q = j.val%q := n
    simpa only [Nat.mod_eq_of_lt i.isLt,Nat.mod_eq_of_lt j.isLt] using z
  let e := Equiv.ofBijective f (Finite.injective_iff_bijective.mp injective)
  calc
    _ = ∑ i : Fin q, circleDistance (x+((f i).val:ℝ)/q) := by
      apply sum_congr rfl
      intro i _
      rw [show x+(i.val:ℝ)*(p/(q:ℝ)) = x+((i.val*p:ℕ):ℝ)/q by push_cast;ring,
        circleDistance_gridMod pq]
    _ = _ := Equiv.sum_comp e (fun i : Fin q => circleDistance (x+(i.val:ℝ)/q))

theorem distanceGrid_balance {q : ℕ} (pq : 0 < q) (x : ℝ) :
    |distanceGrid q x-(q:ℝ)/4| ≤ 1 := by
  let k := q/2
  have qpos : (0:ℝ) < q := Nat.cast_pos.mpr pq
  have k₂ : 2*k ≤ q := by dsimp [k];omega
  have l₂ : q ≤ 2*k+1 := by dsimp [k];omega
  have lk : |(k:ℝ)/q-1/2| ≤ 1/q := by
    have up : (k:ℝ)/q ≤ 1/2 :=
      (div_le_iff₀ qpos).mpr (by
        have z : (2:ℝ)*k ≤ q := by exact_mod_cast k₂
        linarith)
    have low : (1:ℝ)/2-1/q ≤ (k:ℝ)/q := by
      have z : (q:ℝ) ≤ 2*k+1 := by exact_mod_cast l₂
      apply (le_div_iff₀ qpos).mpr
      field_simp [qpos.ne']
      linarith
    rw [abs_le]
    constructor <;> linarith
  have s : distanceGrid q x + distanceGrid q (x+1/2) = (q:ℝ)/2 := by
    unfold distanceGrid
    rw [← sum_add_distrib,show (q:ℝ)/2=∑ _ : Fin q, (1/2:ℝ) by simp [div_eq_mul_inv]]
    apply sum_congr rfl
    intro i _
    rw [show (x+1/2)+(i.val:ℝ)/q = (x+(i.val:ℝ)/q)+1/2 by ring]
    exact circleDistance_half _
  have g : |distanceGrid q x-distanceGrid q (x+1/2)| ≤ 1 := by
    rw [← distanceGrid_shift pq x k]
    unfold distanceGrid
    rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g:=fun _ : Fin q => 1/(q:ℝ)) fun i _ => ?_).trans_eq ?_)
    · refine (circleDistance_lipschitz _ _).trans ?_
      rw [show (x+(k:ℝ)/q+(i.val:ℝ)/q) - (x+1/2+(i.val:ℝ)/q) = (k:ℝ)/q-1/2 by ring]
      exact lk
    · simp [qpos.ne']
  rw [abs_le] at g ⊢
  constructor <;> linarith only [g.1,g.2,s]

theorem distanceRational_balance (r : ℚ) (x : ℝ) :
    |(∑ i : Fin r.den, circleDistance (x+(i.val:ℝ)*(r:ℝ)))-(r.den:ℝ)/4| ≤ 1 := by
  have d := r.reduced
  have a : (r.num.natAbs:ℝ) = |(r.num:ℝ)| := by rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]
  rcases le_total 0 r.num with p|p
  · have eq : (r:ℝ) = (r.num.natAbs:ℝ)/(r.den:ℝ) := by
      rw [Rat.cast_def,a,abs_of_nonneg (show (0:ℝ)≤r.num by exact_mod_cast p)]
    rw [eq,distanceGrid_rational r.pos d]
    exact distanceGrid_balance r.pos x
  · have eq : (r:ℝ) = -((r.num.natAbs:ℝ)/(r.den:ℝ)) := by
      rw [Rat.cast_def,a,abs_of_nonpos (show (r.num:ℝ)≤0 by exact_mod_cast p),neg_div,neg_neg]
    rw [eq]
    have e (i : Fin r.den) :
        circleDistance (x+(i.val:ℝ)*(-((r.num.natAbs:ℝ)/(r.den:ℝ)))) =
          circleDistance (-x+(i.val:ℝ)*((r.num.natAbs:ℝ)/(r.den:ℝ))) := by
      rw [← circleDistance_neg (-x+(i.val:ℝ)*((r.num.natAbs:ℝ)/(r.den:ℝ)))]
      congr 1
      ring
    simp_rw [e]
    rw [distanceGrid_rational r.pos d]
    exact distanceGrid_balance r.pos (-x)
