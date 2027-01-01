import Core.Matrix157
import Core.Rec157
import Core.Return156
noncomputable section
namespace II157
open II105 II106 II107 II108 II150 II151 II153 Finset PowerSeries
open scoped Classical
variable {K L : Type} [Field K] [CharZero K] [NormedField L]
    {l q m M J v w : ℕ} [hp : Fact l.Prime] [NormedAlgebra ℚ_[l] L]
    {j : K →+* L} {I : Type} {G : I → Type} {N : I → Set (K × K)}
    {t : Data l q I G} {u : Fin m → Index q G N}


open II154.Raw
variable {R : Subring K}
abbrev Rect (P Q : Polynomial R) := Fin P.natDegree × Fin Q.natDegree

def liftSeries (R : Subring K) (f : PowerSeries K) (h : ∀ n, coeff n f ∈ R) :
    PowerSeries R := mk fun n => ⟨_,h n⟩
omit [CharZero K] in
theorem liftMap (f : PowerSeries K) (h : ∀ n, coeff n f ∈ R) :
    PowerSeries.map R.subtype (liftSeries R f h) = f := by
  ext n
  simp [liftSeries]
def entry {S : Type} [CommRing S] (P Q : Polynomial R)
    (ρ : R →+* S) (A B D U : PowerSeries S) (l d : ℕ) (a b : Rect P Q) :=
  if d = 1 then
    (if a = b then A else 0) +
    (if a.1 = b.1 then C (ρ (mulX Q a.2 b.2)) * D else 0)
  else if d = l then
    (if a.2 = b.2 then C (ρ (mulX P a.1 b.1)) * B else 0)
  else if a = b then (l : PowerSeries S) * U else 0

def baseEntry (P Q : Polynomial R) (t : Data l q I G) (i : I) (d : ℕ) :=
  entry P Q R.subtype (liftP K (t.A i)).toPowerSeries
    (liftP K (t.B i)).toPowerSeries (liftP K (t.D i)).toPowerSeries
    (liftP K (t.P i d)).toPowerSeries l d

def seedAt (P Q : Polynomial R) (a : Rect P Q) := a.1.val = 0 ∧ a.2.val = 0
open II119
variable (j : K →+* L) (P Q : Polynomial (base l j)) (t : Data l q I G) (i : I) (g : G i)

theorem entries (d : ↥(alphabet t i)) :
    ∃ A : Rect P Q → Rect P Q → PowerSeries (base l j),
      ∀ a b, PowerSeries.map (base l j).subtype (A a b) = baseEntry P Q t i d.val a b := by
  let R := base l j
  have aux : ∃ U : PowerSeries R, d.val ≠ 1 → d.val ≠ l →
      PowerSeries.map R.subtype U = (liftP K (t.P i d.val)).toPowerSeries := by
    by_cases h : d.val ∈ t.more i
    · exact ⟨_, fun _ _ => liftMap _ (integral j ((t.ok i).2.2.2.1 d.val h).2.2)⟩
    exact ⟨0,fun h1 hl => False.elim (h (by simpa [alphabet,h1,hl] using d.property))⟩
  obtain ⟨U,hU⟩ := aux
  refine ⟨entry P Q (RingHom.id R)
    (liftSeries R _ (integral j (t.ok i).1))
    (liftSeries R _ (integral j (t.ok i).2.1))
    (liftSeries R _ (integral j (t.ok i).2.2.1)) U l d.val,?_⟩
  intro a b
  by_cases h : d.val = 1
  · simp [baseEntry,entry,h,apply_ite (PowerSeries.map (base l j).subtype),liftMap,R]
  by_cases k : d.val = l
  · simp [baseEntry,entry,k,hp.out.ne_one,apply_ite (PowerSeries.map (base l j).subtype),liftMap,R]
  simp [baseEntry,entry,h,k,apply_ite (PowerSeries.map (base l j).subtype),show PowerSeries.map (base l j).subtype U = _ from hU h k]


def col (hq : 2 ≤ q) (Y : Rect P Q → PowerSeries (base l j)) :=
  let Z := PowerSeries.map (base l j).subtype ∘ Y
  (∀ a, coeff 0 (Y a) = 0) ∧ ∀ a, Z a =
    (if seedAt P Q a then input t K i g else 0) +
    ∑ d : ↥(alphabet t i), ∑ b, baseEntry P Q t i d.val a b *
      expand (q*d.val) (by have := letter t i hq _ d.property; omega) (Z b)
theorem column (hq : 2 ≤ q) : ∃ Y, col j P Q t i g hq Y := by
  let R := base l j
  let u := liftSeries R _ (integralInput j t i g)
  have zero : coeff 0 u = 0 := by
    apply (show Function.Injective R.subtype from fun _ _ e => Subtype.ext e)
    rw [← coeff_map,map_zero]
    unfold u
    rw [liftMap,coeff_zero_eq_constantCoeff,input,map_mul,Polynomial.constantCoeff_coe,
      liftP,liftP,Polynomial.coeff_map,Polynomial.coeff_zero_eq_eval_zero,
      ((t.ok i).2.2.2.2 g).2.1,map_zero,mul_zero]
  choose A hA using entries j P Q t i
  obtain ⟨Y,y,h⟩ := recExists (fun a => if seedAt P Q a then u else 0)
    (by intro a; split; exact zero; simp) A (fun d => q*d.val)
    (fun d => letter t i hq d.val d.property)
  refine ⟨Y,y,?_⟩
  intro a
  simpa only [map_add,map_sum,map_mul,hA,PowerSeries.map_expand,apply_ite,
    map_zero,u,liftMap,Function.comp_apply,R] using congrArg (PowerSeries.map R.subtype) (h a)
