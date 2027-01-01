import ArticleOne.I4BaseNormSections
import ArticleOne.I4DispersaBasis
import ArticleOne.I4DispersaSeries
noncomputable section
namespace I4Dispersa
open Finset
open ArticleI I4Base.Moduli I4Base.Norm Real Filter
open scoped Classical
variable {S : Alphabet} {F ι : Type} [Field F] [Fintype ι] {d p₀ : ℕ}

theorem Scheme.costSmall (s : Scheme S p₀) (d : ℕ) :
    Subpower s.m (fun H => cost S (s.m H) d) := by
  intro δ hd
  let e := δ/((S.card:ℝ)+1)
  have he : 0 < e := by unfold e; positivity
  filter_upwards [s.good e he,((tendsto_rpow_atTop he).comp s.grow).eventually
    (eventually_ge_atTop (↑(max 1 d):ℝ))] with H h grow
  have pos : (0:ℝ) < s.m H := by exact_mod_cast h.pos
  unfold cost costBound
  rw [Nat.cast_mul,Nat.cast_pow]
  apply le_trans (mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) h.small S.card)
    (show (↑(max 1 d):ℝ) ≤ (s.m H:ℝ)^e from grow) (Nat.cast_nonneg _) (by positivity))
  rw [← Real.rpow_mul_natCast pos.le,← Real.rpow_add pos]
  have eq : e * S.card + e = δ := by unfold e; field_simp
  rw [eq]

theorem sameScheme (hs : PrimeSet S) (hp : p₀.Prime) (out : p₀ ∉ S)
    (logs : LogInput S) (D : MvPolynomial S F) (hd : D.coeff 0 = 1) (dd : D.totalDegree ≤ d)
    (B : ι → MvPowerSeries S F) (ind : IndependentClasses B)
    (h : ∀ i, ∃ N : MvPolynomial S F, N.totalDegree ≤ d ∧ (D : MvPowerSeries S F)*B i = N) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ s : Scheme S p₀,
      Subpower s.m (fun H => cost S (s.m H) d) ∧
      (∀ᶠ H in atTop, Nonempty (SectionBasis B (s.m H) d)) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ H in atTop, ∀ P : SectionBasis B (s.m H) d,
        (P.R : ℝ) ≤ (s.m H : ℝ)^ε) ∧
      (∀ p : ℕ → ℕ, Subpower s.m p → ∀ᶠ H in atTop,
        ContactFor S H (s.m H) (cost S (s.m H) d) (p H) δ) := by
  obtain ⟨δ,pos,s,contact⟩ := sparseOrder hs hp out logs
  refine ⟨δ,pos,s,s.costSmall d,?_,?_,?_⟩
  · filter_upwards [s.good 1 zero_lt_one] with H g
    exact basisAt g D hd dd B ind h
  · intro ε he
    filter_upwards [s.costSmall (Fintype.card ι) ε he] with H bound
    intro P
    have le : P.R ≤ cost S (s.m H) (Fintype.card ι) :=
      P.count.trans (by rw [mul_comm]; exact Nat.mul_le_mul_left _ (le_max_right _ _))
    exact (Nat.cast_le.mpr le).trans bound
  · intro p pr
    filter_upwards [contact _ p (s.costSmall d) pr] with H ct
    exact ct.1
end I4Dispersa
