import ArticleOne.I4BaseExclude
noncomputable section
namespace I4Base.Reduction
open NumberField Finset Real Filter I4Dispersa ArticleI MvPowerSeries
open scoped NumberField Classical
variable {K J : Type} [Field K] [NumberField K] [Fintype J] {S : Alphabet} {p₀ : ℕ}
    {B : J → MvPowerSeries S K} {A : ℝ} {d m H q q' : ℕ} {δ : ℝ}

def degree (A : ℝ) (u R : ℕ) := ⌈A*u*R⌉₊
def before (S : Alphabet) (t : ℕ) (A : ℝ) (u m : ℕ) :=
  degree A u (t * Moduli.period m ^ S.card)

theorem Holds.restrict {P : SectionBasis B m d} (h : Holds P H q δ) (le : q' ≤ q) :
    Holds P H q' δ := by
  intro τ I inst t e inj bound
  exact h τ t e inj (fun j => ⟨(bound j).1,(bound j).2.trans le⟩)

theorem after (P : SectionBasis B m d) (ha : 0 ≤ A) (u : ℕ)
    (h : Holds P H (before S (Fintype.card J) A u m) δ) :
    Holds P H (degree A u P.R) δ := by
  apply h.restrict
  apply Nat.ceil_mono
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr P.count) (by positivity)

theorem growNat (s : Scheme S p₀) : Tendsto s.m atTop atTop := by
  apply tendsto_atTop.2
  intro N
  filter_upwards [s.grow.eventually (eventually_ge_atTop (N:ℝ))] with H l
  exact_mod_cast l

theorem beforeSmall (s : Scheme S p₀) (t : ℕ) (ha : 0 ≤ A) (u : ℕ) :
    Subpower s.m (fun H => before S t A u (s.m H)) := by
  have g := growNat s
  have a : Tiny s.m (fun H => (cost S (s.m H) t : ℝ)) := s.costSmall t
  have b := ((tinyConst g (A*u)).mul a g (fun _ => Nat.cast_nonneg _)).add (tinyConst g 1) g
  intro ε he
  filter_upwards [b ε he] with H h
  have l : t * Moduli.period (s.m H) ^ S.card ≤ cost S (s.m H) t := by
    rw [mul_comm]; exact Nat.mul_le_mul_left _ (le_max_right _ _)
  unfold before degree
  exact (Nat.ceil_lt_add_one (by positivity)).le.trans
    ((add_le_add (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr l) (by positivity)) le_rfl).trans h)
end I4Base.Reduction
