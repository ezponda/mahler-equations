import CandidateII.Joint.LongLift

/-!
# Density of the kernels (Article II, Lemma 3.10, `norm:density`)

Printed statement: assume the logarithmic part of (K2) and `a, b ≠ 0`; assume (K1) only for each pair `(c, m)`
compared with itself, with `e = 1` and `e' = M` a power of `ℓ`. Then the Zariski closure of `⋃_{r ≥ 1} K_r` is
`G`.

`kernels_dense` proves it for the actual reduced system of a finite list of blocks, orders and derivatives
(`r`, with `Represents g a gp r`), at all Witt levels: `II150.kernels` is the union of the kernels of the
iterates of the homogeneous map, and `II150.dense` says that only the zero polynomial vanishes on it. The
hypotheses are `Long.KernelLocal`, clause by clause those of the print, at the sites `(c, m)` with `m ≥ 1`
prime to `ℓ` and to `q` (`II106.valid`).

Difference: the hypotheses are asked at every valid site, and in the print they are asked at the sites of the
list. `Ω` is the field `O C` of the setup.

No external input.
-/

set_option autoImplicit false

noncomputable section
namespace CandidateII.Joint
open II105 II106 II108 II150 II151 II153 II155 II156 II161 II164 II154 II159 II157
open CandidateII.Joint.Long (KernelLocal NonzeroWeights)
open scoped Classical

/-- `a ≠ 0` and `b ≠ 0` at the site `(c, 1)` give `Ā_c ≠ 0` and `B̄_c ≠ 0`. -/
theorem nonzeroWeights_of_kernelLocal {l q : ℕ} {I : Type} {G : I → Type} {t : Data l q I G}
    {C Ω E : Type} [Field C] [Field Ω] [Field E] {w : World C Ω E} (h : KernelLocal t w) :
    NonzeroWeights C t := by
  have v : valid l q 1 := ⟨one_pos, Nat.coprime_one_left _⟩
  have non (P : Polynomial ℚ) (hP : weightAt w 1 P ≠ 0) : red C P ≠ 0 := by
    intro e
    apply hP
    simp [weightAt, e]
  exact fun i => mul_ne_zero (non _ (h i 1 v).1) (non _ (h i 1 v).2.1)

variable {K L : Type} [Field K] [CharZero K] [NormedField L]
    {l q m M J : ℕ} [hp : Fact l.Prime] [NormedAlgebra ℚ_[l] L]
    {j : K →+* L} {I : Type} {G : I → Type} {N : I → Set (K × K)}
    {t : Data l q I G} {u : Fin m → Index q G N}
    {T : Tags N G} {d : Pair l j T J} {C : Type} [Field C] [Algebra (ZMod l) C]
    [CharP C l] [CharP (O C) l] [IsAlgClosed C]

/-- **Lemma 3.10** (`norm:density`): the kernels of the iterates of the homogeneous map are dense. -/
theorem kernels_dense (g : Grid t j u M J) (a : Model t d) (gp : g.par = a.par)
    (r : LocalRows C g.columns.dim) (rep : Represents g a gp r) (w : Setup C q)
    (cop : Nat.Coprime q l) (loc : KernelLocal t w.world) :
    II150.dense (kernels g.columns w.world (r.sys 0)) :=
  Long.II164.liftDensity g a gp r rep w cop (nonzeroWeights_of_kernelLocal loc)
    (Long.II166.firstLevel g a gp r rep w loc cop)

end CandidateII.Joint
