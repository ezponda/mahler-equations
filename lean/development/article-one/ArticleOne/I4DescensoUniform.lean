import ArticleOne.I4Descenso
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
namespace I4Descenso
open Real Filter
noncomputable section

structure Parameters (l D : ℕ) (ρ δ m η : ℝ) : Prop where
  many : 2 ≤ l
  positive : 0 < ρ
  upper : ρ < 1 / (100*((l:ℝ)+1)*(D+1))
  delta : δ = ρ / (100*((l:ℝ)+1)*(D+1))
  mesh : m = δ/(4*l)
  width : η = δ/(8*l)

variable {l D : ℕ} {ρ δ m η : ℝ}

theorem Parameters.bounds (h : Parameters l D ρ δ m η) :
    0 < η ∧ η < m ∧ m < δ ∧ (l:ℝ)*δ < ρ ∧ δ < ρ ∧
    (2*(D:ℝ)+5)*ρ < 1/2 ∧ ρ < 1/100 := by
  have lp : (2:ℝ) ≤ l := by exact_mod_cast h.many
  have rp := h.positive
  have den : (0:ℝ) < 100*((l:ℝ)+1)*(D+1) := by positivity
  have up := (lt_div_iff₀ den).mp h.upper
  have dp : 0 < δ := by rw [h.delta]; positivity
  have low : (l:ℝ) < 100*((l:ℝ)+1)*(D+1) := by nlinarith
  have e : (l:ℝ)*δ < ρ := by
    rw [h.delta,← mul_div_assoc,div_lt_iff₀ den]
    exact (mul_lt_mul_of_pos_right low rp).trans_eq (mul_comm _ _)
  have f : (2*(D:ℝ)+5)*ρ < 1/2 := by
    nlinarith [mul_lt_mul_of_pos_right (show 2*(2*(D:ℝ)+5) < 100*((l:ℝ)+1)*(D+1) by nlinarith) rp]
  refine ⟨by rw [h.width]; positivity,?_,?_,e,by nlinarith,f,?_⟩
  · rw [h.width,h.mesh]
    exact div_lt_div_of_pos_left dp (by positivity) (by linarith)
  · rw [h.mesh,div_lt_iff₀ (by positivity : 0 < 4*(l:ℝ))]
    nlinarith
  · nlinarith [mul_lt_mul_of_pos_right (show (100:ℝ) < 100*((l:ℝ)+1)*(D+1) by nlinarith) rp]

theorem absorb {a b : ℝ} (lt : a < b) (A : ℝ) :
    ∀ᶠ q : ℝ in atTop, A*q^a ≤ q^b := by
  filter_upwards [(tendsto_rpow_atTop (sub_pos.mpr lt)).eventually_ge_atTop A,
    eventually_gt_atTop (0:ℝ)] with q h p
  apply (mul_le_mul_of_nonneg_right h (rpow_nonneg p.le a)).trans
  rw [← rpow_add p,sub_add_cancel]

def widthAt (η : ℝ) (Q : ℕ) := ⌊(Q:ℝ)^η⌋₊
def cutAt (ρ : ℝ) (Q : ℕ) := ⌊(Q:ℝ)^((1:ℝ)/2+ρ)⌋₊

structure Uniform (Q : ℕ) (ρ δ m η C F : ℝ) : Prop where
  large : 1 < (Q:ℝ)
  offset : (widthAt η Q:ℝ) ≤ C*(Q:ℝ)^ρ
  gap : widthAt η Q ≤ cutAt ρ Q
  margin : (cutAt ρ Q:ℝ) ≤ (Q:ℝ)^((1:ℝ)/2+ρ)
  high : ∀ H : ℕ, (Q:ℝ)^m ≤ H → widthAt η Q < H
  small : ∀ H e : ℕ, H^2 < Q → (e:ℝ) ≤ C → H*e ≤ cutAt ρ Q
  root : ∀ s : ℕ, Q ≤ s^2 → widthAt η Q < s
  below : ∀ s : ℕ, s^2 < Q → s ≤ cutAt ρ Q
  size : ∀ f : ℕ, (f:ℝ) ≤ F → (Q:ℝ)^ρ*f ≤ (Q:ℝ)^(2*ρ)
  spare : ((Q:ℝ)^(2*ρ)*widthAt η Q)^2 < Q
  outside : ∀ f : ℕ, (f:ℝ) ≤ F → (f:ℝ)*widthAt η Q ≤ (Q:ℝ)^(1-δ)
  reserve : ∀ u f : ℕ, (u:ℝ) ≤ 2*(Q:ℝ)^ρ → (f:ℝ) ≤ F →
    (↑(u*Q+widthAt η Q):ℝ)*f ≤ C*(Q:ℝ)^(2*ρ)*(Q:ℝ)^(1-δ)
theorem uniform (h : Parameters l D ρ δ m η) (C F : ℝ) (cp : 2 ≤ C) :
    ∀ᶠ Q : ℕ in atTop, Uniform Q ρ δ m η C F := by
  obtain ⟨ep,em,md,_,dr,_,rp⟩ := h.bounds
  have limits : ∀ᶠ q : ℝ in atTop, 1 < q ∧ C*q^(1/2:ℝ) ≤ q^((1:ℝ)/2+ρ) ∧
      F*q^ρ ≤ q^(2*ρ) ∧ F*q^η ≤ q^(1-δ) ∧ 3*F*q^(ρ+1) ≤ q^(2*ρ+(1-δ)) :=
    (eventually_gt_atTop _).and ((absorb (by linarith) C).and ((absorb (by linarith) F).and
      ((absorb (by linarith) F).and (absorb (by linarith) (3*F)))))
  filter_upwards [tendsto_natCast_atTop_atTop.eventually limits] with Q all
  obtain ⟨large,small,size,outside,res⟩ := all
  have qp : 0 < (Q:ℝ) := by linarith
  have fl : (widthAt η Q:ℝ) ≤ (Q:ℝ)^η := Nat.floor_le (by positivity)
  have wr := fl.trans (rpow_le_rpow_of_exponent_le large.le (show η ≤ ρ by linarith))
  have below (s : ℕ) (hs : s^2 < Q) : (s:ℝ) ≤ (Q:ℝ)^(1/2:ℝ) := by
    rw [← sqrt_eq_rpow]
    exact (le_sqrt (by positivity) qp.le).mpr (by exact_mod_cast hs.le)
  have sm (s e : ℕ) (hs : s^2 < Q) (he : (e:ℝ) ≤ C) : s*e ≤ cutAt ρ Q := by
    apply Nat.le_floor
    rw [Nat.cast_mul,mul_comm]
    exact (mul_le_mul he (below s hs) (by positivity) (by linarith)).trans small
  have spare : ((Q:ℝ)^(2*ρ)*widthAt η Q)^2 < (Q:ℝ) := by
    apply lt_of_le_of_lt (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left fl
      (by positivity : 0 ≤ (Q:ℝ)^(2*ρ))) 2)
    rw [← rpow_add qp,← rpow_natCast,← rpow_mul qp.le]
    norm_num
    exact (rpow_lt_rpow_of_exponent_lt large (show (2*ρ+η)*2 < 1 by linarith)).trans_eq (rpow_one (Q:ℝ))
  refine ⟨large,wr.trans (le_mul_of_one_le_left (by positivity) (by linarith)),
    Nat.le_floor (wr.trans (rpow_le_rpow_of_exponent_le large.le (by linarith))),
    Nat.floor_le (by positivity),?_,sm,?_,?_,?_,spare,?_,?_⟩
  · intro H hh
    exact_mod_cast fl.trans_lt ((rpow_lt_rpow_of_exponent_lt large em).trans_le hh)
  · intro s hs
    by_contra! no
    have le : (s:ℝ) ≤ (Q:ℝ)^(2*ρ)*widthAt η Q :=
      (Nat.cast_le.mpr no).trans (le_mul_of_one_le_left (by positivity)
        (one_le_rpow large.le (by linarith)))
    exact (not_lt_of_ge hs) (by exact_mod_cast (pow_le_pow_left₀ (by positivity) le 2).trans_lt spare)
  · intro s hs
    simpa using sm s 1 hs (by norm_num; linarith)
  · intro f hf
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_right hf (by positivity)).trans size
  · intro f hf
    exact (mul_le_mul hf fl (by positivity) ((Nat.cast_nonneg _).trans hf)).trans outside
  intro u f hu hf
  have bound : (↑(u*Q+widthAt η Q):ℝ) ≤ 3*(Q:ℝ)^(ρ+1) := by
    rw [rpow_add qp,rpow_one]
    push_cast
    nlinarith [mul_le_mul_of_nonneg_right hu qp.le, le_mul_of_one_le_right
      (show 0 ≤ (Q:ℝ)^ρ by positivity) large.le]
  have h1 := mul_le_mul bound hf (Nat.cast_nonneg f) (by positivity)
  rw [show 3*(Q:ℝ)^(ρ+1)*F = 3*F*(Q:ℝ)^(ρ+1) by ring] at h1
  rw [mul_assoc,← rpow_add qp]
  exact (h1.trans res).trans (le_mul_of_one_le_left (by positivity) (by linarith))
end
end I4Descenso
