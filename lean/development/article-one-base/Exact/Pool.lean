import Exact.Room

/-! A coordinate-free finite alphabet of possible coefficient values.
Separation at the original embedding bounds its cardinality. -/
noncomputable section
namespace ArticleI
open scoped Classical
variable {s : Constants} {B : ℝ} {n : ℕ}

def Pool (s : Constants) (n : ℕ) := {x : K // Weight s n x}

def bin (R : ℕ) (x : ℝ) : ℕ := ⌊(x+R)*(2*R)⌋₊

theorem binRange {R : ℕ} {x : ℝ} (h : |x| ≤ R) : bin R x < 4*R^2+1 := by
  apply Nat.lt_add_one_of_le
  have a : 0 ≤ (x+R)*(2*R) := mul_nonneg (by linarith [(abs_le.mp h).1]) (by positivity)
  have e := Nat.floor_le a
  have u : (bin R x : ℝ) ≤ 4*(R:ℝ)^2 := by
    unfold bin
    nlinarith [mul_le_mul_of_nonneg_right (abs_le.mp h).2 (Nat.cast_nonneg (α:=ℝ) R)]
  exact_mod_cast u

theorem binClose {R : ℕ} {x y : ℝ} (h : |x| ≤ R) (k : |y| ≤ R)
    (e : bin R x = bin R y) : |x-y| * R < 1/2 := by
  have a : 0 ≤ (x+R)*(2*R) := mul_nonneg (by linarith [(abs_le.mp h).1]) (by positivity)
  have b : 0 ≤ (y+R)*(2*R) := mul_nonneg (by linarith [(abs_le.mp k).1]) (by positivity)
  have ax := Nat.floor_le a
  have ay := Nat.floor_le b
  have bx := Nat.lt_floor_add_one ((x+R)*(2*R))
  have by' := Nat.lt_floor_add_one ((y+R)*(2*R))
  unfold bin at e
  rw [e] at ax bx
  rw [← abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) R),← abs_mul,abs_lt]
  constructor <;> nlinarith

theorem codedPool (hb : 2 ≤ B) (bounds : Estimate s B) (R : ℕ) (hr : B^(n+1) ≤ R) :
    Nonempty (Pool s n ↪ (Fin (4*R^2+1) × Fin (4*R^2+1))) := by
  let z (x : Pool s n) := embed x.val
  have u (x : Pool s n) : ‖z x‖ ≤ R := (bounds n _ x.property).1.trans
    ((pow_le_pow_right₀ (by linarith : 1 ≤ B) (Nat.le_succ n)).trans hr)
  have a (x) := (Complex.abs_re_le_norm (z x)).trans (u x)
  have b (x) := (Complex.abs_im_le_norm (z x)).trans (u x)
  refine ⟨⟨fun x => (⟨_,binRange (a x)⟩,⟨_,binRange (b x)⟩),?_⟩⟩
  intro x y e
  have re := binClose (a x) (a y) (congrArg (fun t => t.1.val) e)
  have im := binClose (b x) (b y) (congrArg (fun t => t.2.val) e)
  apply Subtype.ext
  by_contra v
  have diff : Weight s (n+1) (x.val-y.val) := weightAdd x.property (.neg y.property)
  have lo := (bounds _ _ diff).2 (sub_ne_zero.mpr v)
  have upper := mul_le_mul_of_nonneg_right (Complex.norm_le_abs_re_add_abs_im (z x-z y))
    (Nat.cast_nonneg (α:=ℝ) R)
  rw [Complex.sub_re,Complex.sub_im] at upper
  have lower := lo.trans (mul_le_mul_of_nonneg_left hr (norm_nonneg _))
  rw [map_sub] at lower
  change 1 ≤ ‖z x-z y‖ * (R:ℝ) at lower
  nlinarith

theorem poolCodes (s : Constants) :
    ∃ C : ℕ, ∀ n : ℕ, Nonempty (Pool s n ↪ Fin (2^(C*(n+1)))) := by
  obtain ⟨B,hb,est⟩ := weightEstimates s
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt B (by norm_num : (1:ℝ) < 2)
  refine ⟨2*(3+2*k),fun n => ?_⟩
  let R := (2^k)^(n+1)
  have e : B^(n+1) ≤ (R:ℝ) := by
    unfold R
    push_cast
    exact pow_le_pow_left₀ (by linarith) hk.le _
  obtain ⟨u⟩ := codedPool hb est R e
  let T := 4*R^2+1
  have rp : 1 ≤ R^2 := by change 0 < R^2; unfold R; positivity
  have bound : T ≤ 2^((3+2*k)*(n+1)) := by
    calc
      _ ≤ 2^3 * R^2 := by unfold T;omega
      _ = 2^(3+2*k*(n+1)) := by
        unfold R
        rw [← pow_mul,← pow_mul,mul_comm _ 2,mul_assoc 2,pow_add];ring
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by nlinarith)
  have card : Fintype.card (Fin T × Fin T) ≤ Fintype.card (Fin (2^(2*(3+2*k)*(n+1)))) := by
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,mul_assoc 2,
      mul_comm 2,pow_mul,pow_two]
    exact Nat.mul_le_mul bound bound
  obtain ⟨v⟩ := Function.Embedding.nonempty_of_card_le card
  exact ⟨u.trans v⟩
end ArticleI
