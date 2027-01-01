import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
namespace I4Descenso.Bands
open Real Filter
noncomputable section

def stage (b : ℝ → ℝ) (R t : ℝ) : ℕ → ℝ
  | 0 => t
  | n+1 => R*b (stage b R t n)

def lower (b : ℝ → ℝ) (η t : ℝ) (D j : ℕ) := stage b (4/η) t (D-1-j)
def upper (b : ℝ → ℝ) (η t : ℝ) (D j : ℕ) :=
  if j < D then b (lower b η t D j) else η*t/4

def Ready (rank : ℝ → ℝ → Prop) (η ε T₀ : ℝ) (D C : ℕ)
    (T U : ℕ → ℝ) (B L : ℝ) :=
  ∀ j < D, T₀ ≤ T j ∧ rank (T j) (U j) ∧ η*T j = 4*U (j+1) ∧
    2 ≤ U (j+1) ∧ C*U j ≤ L ∧ B+j*L ≤ ε*(exp (η*T j)-1)

variable {η ε : ℝ} {D : ℕ}

theorem construct (rank : ℝ → ℝ → Prop) (b : ℝ → ℝ) (a T₀ : ℝ) (C : ℕ)
    (hp : 0 < η) (hm : η ≤ 4) (ep : 0 < ε)
    (band : ∀ᶠ y : ℝ in atTop, rank y (b y))
    (growth : ∀ᶠ y : ℝ in atTop, y ≤ b y ∧ b y ≤ y^a) :
    ∀ᶠ t : ℝ in atTop, ∃ L, Ready rank η ε T₀ D C (lower b η t D) (upper b η t D)
      (ε/2*exp (η*t)) L := by
  let R := 4/η
  have r : 1 ≤ R := (le_div_iff₀ hp).mpr (by linarith)
  obtain ⟨N,ok⟩ := eventually_atTop.1 (band.and growth)
  let A := (a+1)^D
  filter_upwards [eventually_ge_atTop N,eventually_ge_atTop T₀,eventually_ge_atTop R,
    eventually_ge_atTop (2:ℝ),eventually_ge_atTop (8/η),
    (tendsto_exp_mul_div_rpow_atTop A η hp).eventually_ge_atTop
      (2*((D:ℝ)*C+ε)/ε)] with t tn t0 tr two big cost
  have tp : 0 < t := by linarith
  have one : 1 ≤ t := by linarith
  let s := stage b R t
  have low (i) : t ≤ s i := by
    induction i with
    | zero => exact le_rfl
    | succ i hi =>
      have l := (ok _ (tn.trans hi)).2.1
      exact (hi.trans l).trans (le_mul_of_one_le_left (tp.le.trans (hi.trans l)) r)
  have mono : Monotone s := by
    apply monotone_nat_of_le_succ
    intro i
    have l := (ok _ (tn.trans (low i))).2.1
    exact l.trans (le_mul_of_one_le_left (tp.le.trans ((low i).trans l)) r)
  have bound (i) : s i ≤ t^((a+1)^i) := by
    induction i with
    | zero => simp [s,stage]
    | succ i ih =>
      have hi := low i
      have l := (ok _ (tn.trans hi)).2
      have z : a+1 ≥ 0 := by
        by_contra! neg
        have bad := rpow_le_rpow_of_exponent_le (one.trans hi) (show a ≤ 0 by linarith)
        rw [rpow_zero] at bad
        linarith [l.1,l.2]
      rw [pow_succ,rpow_mul tp.le]
      refine le_trans ?_ (rpow_le_rpow (tp.le.trans hi) ih z)
      rw [rpow_add (tp.trans_le hi),rpow_one,mul_comm]
      exact mul_le_mul (tr.trans hi) l.2 (tp.le.trans (hi.trans l.1)) (tp.le.trans hi)
  have pow1 : 1 ≤ t^A := one.trans ((low D).trans (bound D))
  have loss : (D:ℝ)*C*t^A+ε ≤ ε/2*exp (η*t) := by
    rw [le_div_iff₀ (by positivity : 0 < t^A),div_mul_eq_mul_div,div_le_iff₀ ep] at cost
    nlinarith [mul_le_mul_of_nonneg_left pow1 ep.le]
  refine ⟨C*t^A,?_⟩
  intro j hj
  let n := D-1-j
  have lo : t ≤ lower b η t D j := low n
  have data := ok _ (tn.trans lo)
  have eq : η*lower b η t D j = 4*upper b η t D (j+1) := by
    unfold upper
    split
    · next lt =>
      unfold lower
      rw [show D-1-j = D-1-(j+1)+1 by omega,stage]
      field_simp
    · rw [lower,show D-1-j = 0 by omega,stage]; ring
  refine ⟨t0.trans lo,by rw [upper,ite_eq_left hj]; exact data.1,eq,?_,?_,?_⟩
  · rw [div_le_iff₀ hp] at big
    nlinarith
  · rw [upper,ite_eq_left hj]
    have y : b (s n) ≤ s (n+1) := le_mul_of_one_le_left
      (tp.le.trans (lo.trans data.2.1)) r
    exact mul_le_mul_of_nonneg_left (y.trans ((mono (show n+1 ≤ D by unfold n; omega)).trans
      (bound D))) (Nat.cast_nonneg _)
  · have cmp := exp_le_exp.mpr (mul_le_mul_of_nonneg_left lo hp.le)
    have jl := mul_le_mul_of_nonneg_right (show (j:ℝ) ≤ D by exact_mod_cast hj.le)
      (show 0 ≤ (C:ℝ)*t^A by positivity)
    nlinarith [mul_le_mul_of_nonneg_left cmp ep.le]

theorem longBands (rank : ℝ → ℝ → Prop) (B T₀ : ℝ) (D C : ℕ)
    (hp : 0 < η) (hm : η ≤ 4) (ep : 0 < ε) (bp : 1 < B)
    (band : ∀ᶠ y : ℝ in atTop, rank y (y^B)) :
    ∀ᶠ t : ℝ in atTop, ∃ L, Ready rank η ε T₀ D C (lower (· ^ B) η t D)
      (upper (· ^ B) η t D) (ε/2*exp (η*t)) L := by
  apply construct rank _ B T₀ C hp hm ep band
  filter_upwards [eventually_ge_atTop (1:ℝ)] with y hy
  exact ⟨by simpa using rpow_le_rpow_of_exponent_le hy bp.le,le_rfl⟩

theorem affineStage (c R t : ℝ) (n : ℕ) :
    stage (· + c) R t n = R^n*t + stage (· + c) R 0 n := by
  induction n with
  | zero => simp [stage]
  | succ n ih => simp only [stage,ih,pow_succ]; ring

def exponent (η ρ : ℝ) (D : ℕ) := 1+2*(1+ρ)/η*(4/η)^(D-1)

theorem shortBands (rank : ℝ → ℝ → Prop) (c T₀ ρ M : ℝ) (C : ℕ)
    (dp : 0 < D) (hp : 0 < η) (hm : η ≤ 4) (ep : 0 < ε) (cp : 0 < c)
    (rp : 0 < ρ) (mp : 0 < M) (band : ∀ᶠ y : ℝ in atTop, rank y (y+c)) :
    ∀ᶠ h : ℝ in atTop, ∃ T U L, Ready rank η ε T₀ D C T U h L ∧
      M*(⌈4*exp ((1+ρ)*U 0)⌉₊:ℝ) < h^exponent η ρ D := by
  have growth : ∀ᶠ y : ℝ in atTop, y ≤ y+c ∧ y+c ≤ y^(2:ℝ) := by
    filter_upwards [eventually_ge_atTop c,eventually_ge_atTop (2:ℝ)] with y yc yt
    rw [rpow_two]
    constructor <;> nlinarith
  have go := construct (D := D) rank (· + c) 2 T₀ C hp hm ep band growth
  let a := 2*(1+ρ)/η*(4/η)^(D-1)
  let b := (1+ρ)*(stage (· + c) (4/η) 0 (D-1)+c)
  have tend : Tendsto (fun h => 2/η*log h) atTop atTop :=
    tendsto_log_atTop.const_mul_atTop (by positivity)
  filter_upwards [tend.eventually go,eventually_ge_atTop (1:ℝ),
    eventually_ge_atTop (2/ε),eventually_gt_atTop (M*(4*exp b+1))] with h data one big gt
  obtain ⟨L,ready⟩ := data
  let t := 2/η*log h
  let U := upper (· + c) η t D
  have pos : 0 < h := by linarith
  have cap : h ≤ ε/2*exp (η*t) := by
    rw [show η*t = log h+log h by unfold t; field_simp; ring,exp_add,exp_log pos]
    rw [div_le_iff₀ ep] at big
    nlinarith [mul_le_mul_of_nonneg_right big pos.le]
  refine ⟨lower (· + c) η t D,U,L,?_,?_⟩
  · intro j hj
    obtain ⟨lo,ra,eq,hi,loss,w⟩ := ready j hj
    exact ⟨lo,ra,eq,hi,loss,(add_le_add_left cap _).trans w⟩
  have eq : (1+ρ)*U 0 = log h*a+b := by
    unfold U upper lower
    rw [ite_eq_left dp,Nat.sub_zero,affineStage]
    unfold t a b
    ring
  have ge : 1 ≤ h^a := one_le_rpow one (by unfold a; positivity)
  have ceil := Nat.ceil_lt_add_one (show 0 ≤ 4*exp ((1+ρ)*U 0) by positivity)
  rw [eq,exp_add,← rpow_def_of_pos pos] at ceil ⊢
  change _ < h^(1+a)
  rw [rpow_add pos,rpow_one]
  calc
    _ ≤ M*(4*exp b+1)*h^a := by
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ mp.le
      nlinarith
    _ < _ := mul_lt_mul_of_pos_right gt (by positivity)
end
end I4Descenso.Bands

namespace I4Descenso.Bands
open Real Filter
theorem fixedHeight {η ε : ℝ} (rank : ℝ → ℝ → Prop) (B T₀ H : ℝ) (D C : ℕ)
    (hp : 0 < η) (hm : η ≤ 4) (ep : 0 < ε) (bp : 1 < B)
    (band : ∀ᶠ y : ℝ in atTop, rank y (y^B)) :
    ∀ᶠ t : ℝ in atTop, ∃ T U L, T (D-1) = t ∧ Ready rank η ε T₀ D C T U H L := by
  have grow : Tendsto (fun t => ε/2*exp (η*t)) atTop atTop :=
    (tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hp)).const_mul_atTop (by positivity)
  filter_upwards [longBands rank B T₀ D C hp hm ep bp band,grow.eventually_ge_atTop H] with t data le
  obtain ⟨L,ready⟩ := data
  refine ⟨lower (· ^ B) η t D,upper (· ^ B) η t D,L,by simp [lower,stage],?_⟩
  intro j hj
  obtain ⟨lo,ra,eq,hi,loss,w⟩ := ready j hj
  exact ⟨lo,ra,eq,hi,loss,(add_le_add_left le _).trans w⟩

theorem measure {r M h η ρ : ℝ} {D n : ℕ} (pos : 0 < r) (cap : -log r ≤ M)
    (room : M*n < h^exponent η ρ D) : exp (-(h^exponent η ρ D)) < r^n := by
  rw [← exp_log pos,← exp_nat_mul,exp_lt_exp]
  linarith [mul_le_mul_of_nonneg_right cap (Nat.cast_nonneg (α := ℝ) n)]
end I4Descenso.Bands

namespace I4Descenso.Bands

theorem admissibleParameters (l D : ℕ) :
    ∃ ρ δ m η : ℝ, 0 < ρ ∧ ρ < 1 / (100*((l:ℝ)+1)*(D+1)) ∧
      δ = ρ / (100*((l:ℝ)+1)*(D+1)) ∧ m = δ/(4*l) ∧ η = δ/(8*l) := by
  let den : ℝ := 100*((l:ℝ)+1)*(D+1)
  have dp : 0 < den := by unfold den; positivity
  let ρ := (1/den)/2
  let δ := ρ/den
  refine ⟨ρ,δ,δ/(4*l),δ/(8*l),?_,?_,rfl,rfl,rfl⟩
  · dsimp [ρ]
    positivity
  · change ρ < 1/den
    unfold ρ
    linarith [one_div_pos.mpr dp]

end I4Descenso.Bands
