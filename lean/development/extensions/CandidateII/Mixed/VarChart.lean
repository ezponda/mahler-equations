import CandidateII.Mixed.ConstChart
import CandidateII.Mixed.JointSpread

/-!
# The chart of a finite window of variable observations

`var_chart`: the stable construction of the completed rectangle (`II153.Grid`, `II154.rows`,
`II159.clear`, `II161.systemFinite`) as a `Chart`. The size of its finite system is
`limit l B H M`, uniformly in the window, as in Lemma `norm:size`.
-/

set_option autoImplicit false

noncomputable section
namespace CandidateII.Mixed

open II105 II106 II107 II108 II150 II151 II153 II154 II155 II156 II157 II159
open scoped Classical

variable {K L : Type} [Field K] [CharZero K] [NormedField L] {l q J : ℕ} [hp : Fact l.Prime]
  [NormedAlgebra ℚ_[l] L] {j : K →+* L} {I : Type} {G : I → Type} {N : I → Set (K × K)}
  {t : Data l q I G} {T : Tags N G} {d : Pair l j T J}
variable (C : Type) [Field C] [Algebra (ZMod l) C] [CharP C l]

/-- The dimension constant of the variable windows. -/
def varWidth (a : Model t d) : ℕ := ∑ x ∈ projected T, Grid.width J a.par x

/-- The exponent of the dimension bound of the variable windows. -/
def varExp (t : Data l q I G) (T : Tags N G) : ℕ := (projected T).sup (Grid.branches t) + 1

/-- **The chart of a variable window.** -/
theorem var_chart (hq : 2 ≤ q) (cop : Nat.Coprime q l) (tests : II106.tests C t) (a : Model t d)
    (co : Coherent hq a) (F : ∀ b : Block N, G b.1 → Germ K)
    (sol : ∀ b g, solves t b.1 b.2.val g (F b g)) :
    ∃ B : ℕ, ∀ (m M : ℕ) (e : Fin m ↪ Window N G q T J), (∀ i, lab (e i).val ≤ M) →
      ∀ b : ℕ, limit l B (high t T) M ≤ b →
      ∃ (g : Grid t j (fun i => (e i).val) M J) (gp : g.par = a.par)
        (r : LocalRows C g.columns.dim) (_ : Represents g a gp r)
        (c : Chart l j C q (by omega) (fun i => series F (e i).val) (l ^ Nat.log l M) b)
        (key : Fin c.n → Fin g.columns.dim), Function.Injective key ∧
        (∀ p, PowerSeries.map (resC (l := l) j C) (c.y p) = II150.reduced C g.columns (key p)) ∧
        c.n ≤ varWidth a * (Finset.univ.image fun i => lab (e i).val).card *
          (Nat.log l M + 1) ^ varExp t T := by
  obtain ⟨B, h⟩ := fits t a
  refine ⟨B, ?_⟩
  intro m M e hM b hb
  let u := fun i => (e i).val
  obtain ⟨g, gp⟩ := Grid.existsGrid (j := j) t u J a.par hM
  have sub : activeBlocks u ⊆ projected T := by
    intro x hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_image.mpr ⟨tag (e i).val, (e i).property.1, rfl⟩
  choose D P h0 hd hP rep using fun z => II159.clear C _ (h g gp sub (g.columns.index z).1)
    _ (g.columns.index z).2.isLt
  let r : LocalRows C g.columns.dim := ⟨D, P, fun i => (h0 i).trans_ne one_ne_zero⟩
  obtain ⟨R⟩ := II154.rows g a gp (fun i => (e i).property.1) (fun i => (e i).property.2)
    (fun _ _ he => e.injective (Subtype.ext he)) F sol
  have bd : ∀ i, localCap g B i ≤ b := fun i => (within g T sub B i).trans hb
  have dim := g.dimension _ sub
  rw [gp] at dim
  exact ⟨g, gp, r, rep, colChart (by omega) g.columns _ R.A R.onto R.evaluation (Nat.log l M)
    g.lengthBound r b (fun i => ⟨(hd i).trans (bd i), (hP i).trans (bd i)⟩)
    (equations g a gp hq co r rep) (II161.allInt g a gp r rep cop tests), id, Function.injective_id,
    fun _ => rfl, dim⟩

end CandidateII.Mixed
