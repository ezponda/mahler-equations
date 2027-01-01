import Exact.IdealDescent
import Exact.PrivateRows
import Mathlib.RingTheory.PowerSeries.Order

/-! Contact of the private difference list and the fixed list gives a
uniform upper bound on the precision of simultaneous private equations. -/
noncomputable section
namespace ArticleI
open MvPolynomial
variable {Y : Type} [Fintype Y] {S : Alphabet} {p k r : ℕ}

def contactList (y : Y → Series) :=
  ∀ d : ℕ, ∃ C : ℕ, ∀ h : ℕ, ∀ P : Form Y, P ≠ 0 → Degrees h d P →
    ∃ n ≤ C*(h+1), PowerSeries.coeff n (aeval (assign PowerSeries.X y) P) ≠ 0

def precision (n : ℕ) := Ideal.span ({PowerSeries.X^n} : Set Series)

theorem productPrecision {u v : Series} {n i j : ℕ} (a : PowerSeries.coeff i u ≠ 0)
    (b : PowerSeries.coeff j v ≠ 0) (e : u*v ∈ precision n) : n ≤ i+j := by
  have g := PowerSeries.nat_le_order (u*v) n
    (PowerSeries.X_pow_dvd_iff.mp (Ideal.mem_span_singleton.mp e))
  rw [PowerSeries.order_mul] at g
  apply ENat.natCast_le_natCast.mp
  rw [ENat.natCast_add]
  exact g.trans (add_le_add (PowerSeries.order_le _ a) (PowerSeries.order_le _ b))

theorem classOfMobile {ι : Type} [Fintype ι] {f : ι → Series}
    (l : LinearIndependent K (mobile p ∘ f)) : LinearIndependent K (cl ∘ f) := by
  rw [Fintype.linearIndependent_iff]
  intro c e
  have z : cl (∑ i, c i • f i) = 0 := by simpa only [map_sum,map_smul,Function.comp_apply] using e
  have h : mobile p (∑ i, c i • f i) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).mpr (rationalFixed p ((Submodule.Quotient.mk_eq_zero _).mp z))
  exact Fintype.linearIndependent_iff.mp l c
    (by simpa only [map_sum,map_smul,Function.comp_apply] using h)

theorem smallerContact {ι : Type} [Fintype ι] {f : ι → Series}
    (ord : OrderOfContact S) (hf : ∀ i, SolutionOn S (f i))
    (l : LinearIndependent K (mobile p ∘ f)) : contactList f := by
  have e : formalInputs f (fun _ => 0) = assign PowerSeries.X f := by
    funext i;cases i <;> simp [formalInputs,assign]
  have z := ord ι f hf (classOfMobile l)
  rwa [e] at z

theorem seriesDescent (hk : k = Fintype.card Y+(r+1)) {y : Y → Series}
    {x : Blocks (k+1) r → Series} (hy : contactList y)
    (hx : contactList (differences x)) (d : ℕ) :
    ∃ C : ℕ, ∀ h n : ℕ, privateSystem (precision n) PowerSeries.X y x h d →
      n ≤ C*(h+1) := by
  obtain ⟨L,step⟩ := idealDescent Y k r d hk
  obtain ⟨F,u⟩ := hy L
  obtain ⟨G,v⟩ := hx L
  refine ⟨(F+G)*(L+1),?_⟩
  intro h n eq
  obtain ⟨D,P,a,b,m,t,e⟩ := step Series _ _ _ _ _ eq
  obtain ⟨i,hi,ci⟩ := u _ D a m
  obtain ⟨j,hj,cj⟩ := v _ P b t
  apply (productPrecision ci cj e).trans
  apply (Nat.add_le_add hi hj).trans
  rw [← Nat.add_mul,mul_assoc]
  exact Nat.mul_le_mul_left _ (by nlinarith)

theorem rotatedDescent (hp : p.Prime) (hs : PrimeSet S) (hk : k = Fintype.card Y+(r+1))
    (ord : OrderOfContact (S.erase p)) {y : Y → Series} (hy : contactList y)
    {f : Fin (r+1) → Series} (hf : ∀ i, SolutionOn S (f i))
    (li : LinearIndependent K (mobile p ∘ f)) :
    ∃ g : Fin (k+1) → Rot p, g 0 = 1 ∧ ∀ d : ℕ, ∃ C : ℕ, ∀ h n : ℕ,
      privateSystem (precision n) PowerSeries.X y (privateRows g f) h d → n ≤ C*(h+1) := by
  obtain ⟨g,e,_,_,diff,ind⟩ := privateDescent hp hs hf li k
  have a : differences (privateRows g f) = privateDifferences g f := by
    funext i
    simp [differences,privateRows,privateDifferences,increment,e,rotateOne]
  have h : contactList (differences (privateRows g f)) := by
    rw [a];exact smallerContact ord diff ind
  exact ⟨g,e,seriesDescent hk hy h⟩
end ArticleI
