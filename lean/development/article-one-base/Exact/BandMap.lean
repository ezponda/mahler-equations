import Exact.SectionBezout
import Exact.WeightRecurrence

/-! A lossless change of indices on formal primitive coordinates.
The tag remembers all numerator primes outside the pair. -/
noncomputable section
namespace ArticleI
open scoped Classical
variable {T : Alphabet}

structure Axis (T : Alphabet) where
  x : T
  y : T
  ne : x ≠ y
  u : ℕ
  v : ℕ
  pu : 0 < u
  pv : 0 < v

namespace Axis
variable (s : Axis T)
abbrev Outside := {j : T // j ≠ s.x ∧ j ≠ s.y}
abbrev Tag := ℤ × (s.Outside → ℤ)
def tag (a : T →₀ ℕ) : s.Tag :=
  (((s.u*a s.x:ℕ) - (s.v*a s.y:ℕ) : ℤ), fun j => a j.val)
def key (a : T →₀ ℕ) := (s.tag a,a s.x)

theorem tagAdd (a b : T →₀ ℕ) : s.tag (a+b) = s.tag a + s.tag b := by
  ext <;> simp [tag,mul_add] ; ring

theorem keyInj : Function.Injective s.key := by
  intro a b e
  have x : a s.x = b s.x := congrArg Prod.snd e
  have h : s.tag a = s.tag b := congrArg Prod.fst e
  have y := congrArg Prod.fst h
  simp only [tag,x,sub_right_inj,Nat.cast_inj] at y
  ext j
  by_cases a1 : j = s.x
  · exact a1 ▸ x
  by_cases a2 : j = s.y
  · rw [a2];exact Nat.eq_of_mul_eq_mul_left s.pv y
  exact Nat.cast_injective (R:=ℤ) (congrFun (congrArg Prod.snd h) ⟨j,a1,a2⟩)

def entry (t : s.Tag) (j : ℕ) : RowRing T →ₗ[K] K :=
  Function.extend s.key (fun a => MvPowerSeries.coeff a) 0 (t,j)

def band (t : s.Tag) : RowRing T →ₗ[K] Series where
  toFun F := PowerSeries.mk fun j => s.entry t j F
  map_add' F G := by ext;simp
  map_smul' c F := by ext;simp

theorem extract (F : RowRing T) (a : T →₀ ℕ) :
    PowerSeries.coeff (a s.x) (s.band (s.tag a) F) = MvPowerSeries.coeff a F := by
  change PowerSeries.coeff (a s.x) (PowerSeries.mk fun j => s.entry (s.tag a) j F) = _
  rw [PowerSeries.coeff_mk,entry,show (s.tag a,a s.x) = s.key a from rfl,
    s.keyInj.extend_apply]

theorem locate {F : RowRing T} {j : ℕ} {t : s.Tag}
    (h : PowerSeries.coeff j (s.band t F) ≠ 0) :
    ∃ a : T →₀ ℕ, s.tag a = t ∧ a s.x = j ∧ MvPowerSeries.coeff a F ≠ 0 := by
  by_cases ex : ∃ a, s.key a = (t,j)
  · obtain ⟨a,e⟩ := ex
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    exact ⟨a,rfl,rfl,by rwa [s.extract] at h⟩
  apply (h _).elim
  change PowerSeries.coeff j (PowerSeries.mk fun i => s.entry t i F) = _
  rw [PowerSeries.coeff_mk,entry,Function.extend_apply' _ _ _ ex]
  rfl

theorem bandShift (t : s.Tag) (b : T →₀ ℕ) (c : K) (F : RowRing T) :
    s.band t (MvPowerSeries.monomial b c * F) =
      PowerSeries.C c * PowerSeries.X^(b s.x) * s.band (t-s.tag b) F := by
  ext j
  rw [mul_assoc,PowerSeries.coeff_C_mul,PowerSeries.coeff_X_pow_mul']
  by_cases ex : ∃ a : T →₀ ℕ, s.tag a = t-s.tag b ∧ b s.x + a s.x = j
  · obtain ⟨a,z,rfl⟩ := ex
    have e : s.tag (b+a) = t := by rw [tagAdd,z,add_sub_cancel]
    rw [if_pos (Nat.le_add_right _ _),Nat.add_sub_cancel_left,← z,s.extract]
    conv_lhs => rw [← Finsupp.add_apply,← e,s.extract,MvPowerSeries.coeff_add_monomial_mul]
  have z : PowerSeries.coeff j (s.band t (MvPowerSeries.monomial b c * F)) = 0 := by
    by_contra v
    obtain ⟨a,e,l,nz⟩ := s.locate v
    rw [MvPowerSeries.coeff_monomial_mul] at nz
    split at nz
    next h =>
      have d := add_tsub_cancel_of_le h
      apply ex
      refine ⟨a-b,?_,?_⟩
      · rw [← e,eq_sub_iff_add_eq,add_comm,← tagAdd,d]
      rw [← Finsupp.add_apply,d,l]
    exact nz rfl
  rw [z]
  split
  next h =>
    have a : PowerSeries.coeff (j-b s.x) (s.band (t-s.tag b) F) = 0 := by
      by_contra v
      obtain ⟨a,e,l,_⟩ := s.locate v
      exact ex ⟨a,e,by rw [l,Nat.add_sub_of_le h]⟩
    rw [a,mul_zero]
  rw [mul_zero]
end Axis
end ArticleI
