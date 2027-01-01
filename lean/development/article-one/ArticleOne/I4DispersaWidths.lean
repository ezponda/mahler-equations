import ArticleOne.I4DispersaScale
import ArticleOne.I4DispersaSeries
noncomputable section
namespace I4Dispersa
open Finset
open ArticleI MvPowerSeries
open scoped Classical
variable {S : Alphabet} {k ι : Type} [Field k] {N p n b J H c E : ℕ} {U L : ℝ}
variable [ExpChar k p] {C : ι → MvPowerSeries S k}

theorem logSupport (s : Scale S N p n b J U L) (lin : (ι → k) →ₗ[k] k)
    (i : Fin N) (hi : i ∈ omegaSet C U lin N) :
    0 < i.val ∧ U ≤ Real.log i.val ∧ Real.log i.val ≤ L := by
  obtain ⟨hx,e⟩ := member s.hs (pow_pos s.hp n) C lin s.cap i hi
  rw [← e,encode,logIndex s.hs]
  exact ⟨indexPos s.hs _,hx.2.1,hx.2.2.1⟩

structure Widths (s : Scale S N p n b J U L) (H c E : ℕ) where
  T : ℝ
  δ : ℝ
  lt : L ≤ (↑(p^n : ℕ) : ℝ)*T
  gap : ∀ a z, weight (primes S) a ≤ T → weight (primes S) z ≤ T → a ≠ z →
      δ ≤ |weight (primes S) a - weight (primes S) z|
  hc : 0 < c
  he : 0 < E
  lower : Real.log (↑(c*H : ℕ) : ℝ)-U < (↑(p^n : ℕ) : ℝ)*δ
  upper : L-Real.log E < (↑(p^n : ℕ) : ℝ)*δ
  middle : 2*Real.log c < (↑(p^n : ℕ) : ℝ)*δ

theorem actualBands (s : Scale S N p n b J U L) (r : Reduced C b)
    (w : Widths s H c E) : Bands (fun i : Fin N => cut C U i.val) H c E J := by
  intro lin _
  let A := omegaSet C U lin N
  have supp := logSupport (C := C) s lin
  refine ⟨?_,?_,?_⟩
  · apply transfer s r lin (A.filter fun i => i.val ≤ c*H) (filter_subset _ _)
      w.lower w.lt w.gap
    intro i hi
    obtain ⟨h,lo⟩ := mem_filter.mp hi
    obtain ⟨pos,l,_⟩ := supp i h
    exact ⟨l,Real.log_le_log (by exact_mod_cast pos) (by exact_mod_cast lo)⟩
  · apply transfer s r lin (A.filter fun i => E < i.val) (filter_subset _ _)
      w.upper w.lt w.gap
    intro i hi
    obtain ⟨h,up⟩ := mem_filter.mp hi
    exact ⟨Real.log_le_log (by exact_mod_cast w.he) (by exact_mod_cast up.le),(supp i h).2.2⟩
  · intro y
    have width : (Real.log y + Real.log c) - (Real.log y - Real.log c) <
        (↑(p^n : ℕ) : ℝ)*w.δ := by linarith [w.middle]
    apply transfer s r lin (A.filter fun i => i.val ≤ c*y ∧ y ≤ c*i.val)
      (filter_subset _ _) width w.lt w.gap
    intro i hi
    obtain ⟨h,lo,up⟩ := mem_filter.mp hi
    have pos := (supp i h).1
    have py : 0 < y := Nat.pos_of_ne_zero (by intro e; simp [e] at lo; omega)
    have one := Real.log_le_log (show (0:ℝ) < i.val by exact_mod_cast pos)
      (show (i.val : ℝ) ≤ (c : ℝ)*y by exact_mod_cast lo)
    have two := Real.log_le_log (show (0:ℝ) < y by exact_mod_cast py)
      (show (y : ℝ) ≤ (c : ℝ)*i.val by exact_mod_cast up)
    have pc := w.hc
    rw [Real.log_mul (by positivity) (by positivity)] at one two
    constructor <;> linarith
end I4Dispersa
