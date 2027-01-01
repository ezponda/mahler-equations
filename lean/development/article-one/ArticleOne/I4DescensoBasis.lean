import ArticleOne.I4DescensoDetection
namespace I4Descenso
open ArticleI ArticleI.Manuscript Finset Filter Real Mesh PowerSeries MvPolynomial
open scoped Classical
noncomputable section
variable {S : Alphabet} {I : Type}

structure BasisSeed where
  g : ℕ
  [nz : NeZero g]
  i : (chosenSeeds g).I
  k : ℕ
attribute [instance] BasisSeed.nz

def BasisSeed.entry (a : BasisSeed) (t : ZMod a.g) : ℚ :=
  if h : IsUnit t then ((Classical.choose (((chosenSeeds a.g).integral a.i).2 h.unit) : ℤ):ℚ)
  else 0

theorem BasisSeed.cast (a : BasisSeed) (t : ZMod a.g) :
    (a.entry t : ℂ) = embed (zeroExtension ((chosenSeeds a.g).v a.i) t) := by
  unfold entry zeroExtension
  split
  · next ht =>
    conv_rhs => rw [Classical.choose_spec (((chosenSeeds a.g).integral a.i).2 ht.unit)]
    simp
  · simp

structure Data (S : Alphabet) (I : Type) where
  kind : I → Option BasisSeed
  c : I → ℕ → ℚ
  supported : ∀ r, ((kind r).elim 0 BasisSeed.g).primeFactors ⊆ S

namespace Data
variable (A : Data S I)
def columns : Columns S I where
  f r := (A.kind r).elim 0 BasisSeed.g
  order r := (A.kind r).elim 0 BasisSeed.k
  psi r s t := A.c r s * (A.kind r).elim 1 (fun a => a.entry (t:ZMod a.g))
  per := by
    intro r s n
    cases A.kind r with
    | none => simp
    | some a => simp
  supported := A.supported

variable [Fintype I]
def modulus := ∏ r, (A.kind r).elim 1 BasisSeed.g
instance modulusNz : NeZero A.modulus := by
  apply NeZero.mk
  apply prod_ne_zero_iff.mpr
  intro r _
  cases A.kind r with
  | none => exact one_ne_zero
  | some a => exact NeZero.ne a.g

def maxOrder := univ.sup A.columns.order

def seed (r : I) (hr : A.columns.f r ≠ 0) : BasisSeed :=
  (A.kind r).get (by
    cases eq : A.kind r with
    | none => exact (hr (by simp [columns,eq])).elim
    | some a => simp)

omit [Fintype I] in
theorem kind_seed (r : I) (hr : A.columns.f r ≠ 0) :
    A.kind r = some (A.seed r hr) := (Option.some_get _).symm

def typed : Typed A.columns A.modulus A.maxOrder A.modulus where
  row r hr :=
    let a := A.seed r hr
    have e : A.kind r = some a := A.kind_seed r hr
    have dv : a.g ∣ A.modulus := by
      have v := dvd_prod_of_mem (fun j => (A.kind j).elim 1 BasisSeed.g) (mem_univ r)
      rw [e] at v
      exact v
    have ord : A.columns.order r = a.k := by simp [columns,e]
    { g := a.g
      eq := by simp [columns,e]
      dvd := dv
      cap := Nat.le_of_dvd (NeZero.pos _) dv
      seed := a.i
      k := ⟨a.k,Nat.lt_succ_of_le (ord.ge.trans (le_sup (f := A.columns.order) (mem_univ r)))⟩
      order := ord
      c := A.c r
      value := by
        intro s t _
        simp [columns,e,BasisSeed.cast] }
end Data
end
end I4Descenso
