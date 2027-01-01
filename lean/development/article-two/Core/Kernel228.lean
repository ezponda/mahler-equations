import Core.Return191
import Core.Order196
noncomputable section
namespace II228
open II191 Finset PowerSeries
open scoped Classical
variable {K : Type} [Field K] {q m M : ℕ}

structure Alphabet (K : Type) [Field K] (q m M : ℕ) where
  S : Finset ℕ
  A : ℕ → Polynomial K
  pq : 0 < q
  pm : 0 < m
  lo : m ∈ S
  hi : M ∈ S
  bounds : ∀ d ∈ S, m ≤ d ∧ d ≤ M
  cop : ∀ d ∈ S, d.Coprime q

abbrev Dual (K : Type) [Field K] := PowerSeries K →ₗ[K] K
abbrev Row (K : Type) [Field K] := ℕ →₀ Dual K

def block (v : Dual K) (w : PowerSeries K) : Dual K :=
  v.comp (LinearMap.mul K _ w)
theorem regular (v : Dual K) (w : PowerSeries K)
    (hv : v ≠ 0) (hw : constantCoeff w ≠ 0) : block v w ≠ 0 := by
  intro e
  apply hv
  ext f
  have H := LinearMap.congr_fun e (w⁻¹*f)
  change v (w*(w⁻¹*f)) = 0 at H
  rwa [← mul_assoc,PowerSeries.mul_inv_cancel _ hw,one_mul] at H

variable (a : Alphabet K q m M) (z : PowerSeries K)
def weight (h n d : ℕ) := Polynomial.aeval (z^(q^h*n)) (a.A d)
def term (h : ℕ) (u : Row K) (b : ℕ × ℕ) :=
  block (u b.1) (weight a z h b.1 b.2)
def step (h : ℕ) (u : Row K) : Row K :=
  ∑ b ∈ u.support ×ˢ a.S, Finsupp.single (b.1*b.2) (term a z h u b)
def transport (u : Row K) : ℕ → Row K
  | 0 => u
  | h+1 => step a z h (transport u h)
theorem entry (h : ℕ) (u : Row K) (k : ℕ) :
    (step a z h u) k =
      ∑ b ∈ ((u.support ×ˢ a.S).filter fun b => b.1*b.2 = k), term a z h u b := by
  simp [step,Finsupp.finsetSum_apply,Finsupp.single_apply,Finset.sum_filter]
def Valid (q : ℕ) (u : Row K) := ∀ n ∈ u.support, 0 < n ∧ n.Coprime q
theorem valid (u : Row K) (hu : Valid q u) (h : ℕ) : Valid q (transport a z u h) := by
  induction h with
  | zero => exact hu
  | succ h ih =>
    intro k hk
    rw [Finsupp.mem_support_iff,transport,entry] at hk
    obtain ⟨⟨n,d⟩,hd,_⟩ := exists_ne_zero_of_sum_ne_zero hk
    obtain ⟨hnd,e⟩ := mem_filter.mp hd
    obtain ⟨hn,hd⟩ := mem_product.mp hnd
    rw [← e]
    exact ⟨Nat.mul_pos (ih n hn).1 (a.pm.trans_le (a.bounds d hd).1),
      (ih n hn).2.mul_left (a.cop d hd)⟩

def run (u : Row K) (hu : Valid q u) : Run (Dual K) q m M where
  letters := a.S
  lo := a.lo
  hi := a.hi
  bounds := a.bounds
  pq := a.pq
  pm := a.pm
  S h := (transport a z u h).support
  valid := valid a z u hu
  term h := term a z h (transport a z u h)
  bad d h n := 0 < n ∧ (a.A d).eval ((constantCoeff z)^(q^h*n)) = 0
  pivot := by
    intro h n d hn hd hb
    apply regular _ _ (Finsupp.mem_support_iff.mp hn)
    have E : constantCoeff (weight a z h n d) =
        (a.A d).eval ((constantCoeff z)^(q^h*n)) := by
      unfold weight
      induction a.A d using Polynomial.induction_on' with
      | add p r p1 r1 => simp only [map_add,p1,r1,Polynomial.eval_add]
      | monomial i c => simp [Polynomial.aeval_monomial]
    rw [E]
    exact fun e => hb ⟨(valid a z u hu h n hn).1,e⟩
  next := by
    intro h k
    rw [Finsupp.mem_support_iff,transport,entry]
end II228
