import Core.World155
noncomputable section
namespace II156
open II105 II106 II107 II108 II150 II151 II153 II154 Finset
open scoped Classical
variable {K L : Type} [Field K] [CharZero K] [NormedField L]
    {l q m M J v w : ℕ} [hp : Fact l.Prime] [NormedAlgebra ℚ_[l] L]
    {j : K →+* L} {I : Type} {G : I → Type} {N : I → Set (K × K)}
    {t : Data l q I G} {u : Fin m → Index q G N}


def cap (l B x n : ℕ) := (B+1)*(1+x)*(n+1)*l^(2*n)
def high (t : Data l q I G) (T : Tags N G) :=
  (projected T).sup (fun b => (t.more b.1).sup id)
def localCap (g : Grid t j u M J) (B : ℕ) (i : Fin g.columns.dim) :=
  let b := (g.columns.index i).1
  cap l B (g.columns.site b) (g.columns.len b)
def limit (l B H M : ℕ) := cap l B (M*(H+1)^(Nat.log l M)) (Nat.log l M+1)
omit [CharZero K] in
theorem within (g : Grid t j u M J) (T : Tags N G) (sub : activeBlocks u ⊆ projected T)
    (B : ℕ) (i : Fin g.columns.dim) : localCap g B i ≤ limit l B (high t T) M := by
  let k := (g.columns.index i).1
  let b := (g.enum k).1
  have h := (reach _ _ _ _ (g.enum k).2.1.property M g.init (Grid.ok (t:=t) b)).2.1
  have r : (t.more b.val.1).sup id ≤ high t T :=
    le_sup (f:=fun a => (t.more a.1).sup id) (sub b.property)
  have s : g.columns.site k ≤ M*(high t T+1)^(Nat.log l M) :=
    h.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right r _) _))
  have p := g.lengthBound k
  exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.add_le_add_left s _))
    (Nat.add_le_add_right p _)) (Nat.pow_le_pow_right hp.out.pos (Nat.mul_le_mul_left 2 p))

theorem overhead (n b : ℕ) (hb : 0 < b) :
    Real.log (((n+1)*b+2 : ℕ) : ℝ) ≤ ((n+1 : ℕ) : ℝ) + 2 + Real.log b := by
  have e : (n+1)*b+2 ≤ (n+1+2)*b := by nlinarith
  apply (Real.log_le_log (by positivity) (Nat.cast_le.mpr e : _ ≤ ((_ : ℕ) : ℝ))).trans
  rw [Nat.cast_mul,Real.log_mul (by positivity) (by positivity)]
  gcongr
  push_cast
  linarith [Real.log_le_sub_one_of_pos (show (0:ℝ) < n+1+2 by positivity)]
