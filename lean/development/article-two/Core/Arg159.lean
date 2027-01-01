import Core.Return157
noncomputable section
namespace II159
open II105 II106 II107 II108 II150 II151 II153 Finset PowerSeries
open scoped Classical
variable {K L : Type} [Field K] [CharZero K] [NormedField L]
    {l q m M J v w : ℕ} [hp : Fact l.Prime] [NormedAlgebra ℚ_[l] L]
    {j : K →+* L} {I : Type} {G : I → Type} {N : I → Set (K × K)}
    {t : Data l q I G} {u : Fin m → Index q G N}


open II154.Raw
variable {R : Subring K}

open II157 II119

variable (j : K →+* L)
theorem integralPoly {p : Polynomial ℚ} (h : good l p) :
    ∃ a : Polynomial (base l j), PowerSeries.map (base l j).subtype (a : PowerSeries (base l j)) =
      (liftP K p).toPowerSeries := by
  have E : liftP K p ∈ Polynomial.lifts (base l j).subtype := by
    refine (Polynomial.lifts_iff_coeff_lifts (f:=(base l j).subtype) _).mpr ?_
    intro n
    exact ⟨⟨(liftP K p).coeff n,by rw [← Polynomial.coeff_coe]; exact integral j h n⟩,rfl⟩
  obtain ⟨a,ha⟩ := (Polynomial.mem_lifts (f:=(base l j).subtype) _).mp E
  refine ⟨a,?_⟩
  rw [← ha]
  ext n
  simp [coeff_map]

def scale (l d : ℕ) := if d = 1 ∨ d = l then 1 else l
variable (P Q : Polynomial (base l j)) (t : Data l q I G) (i : I)
theorem polyEntry (d : ↥(alphabet t i)) (a b : Rect P Q) :
    ∃ u : Polynomial (base l j), (scale l d.val : PowerSeries K) *
      PowerSeries.map (base l j).subtype (u : PowerSeries (base l j)) =
      baseEntry P Q t i d.val a b := by
  let R := base l j
  by_cases h : d.val = 1
  · obtain ⟨A,hA⟩ := integralPoly j (t.ok i).1
    obtain ⟨D,hD⟩ := integralPoly j (t.ok i).2.2.1
    refine ⟨(if a = b then A else 0) +
      (if a.1 = b.1 then Polynomial.C (mulX Q a.2 b.2) * D else 0),?_⟩
    by_cases u : a = b <;> by_cases v : a.1 = b.1 <;>
      simp [baseEntry,II157.entry,scale,h,u,v,hA,hD]
  by_cases k : d.val = l
  · obtain ⟨B,hB⟩ := integralPoly j (t.ok i).2.1
    refine ⟨if a.2 = b.2 then Polynomial.C (mulX P a.1 b.1) * B else 0,?_⟩
    by_cases v : a.2 = b.2 <;> simp [baseEntry,II157.entry,scale,k,hp.out.ne_one,v,hB]
  have m : d.val ∈ t.more i := by simpa [alphabet,h,k] using d.property
  obtain ⟨U,hU⟩ := integralPoly j ((t.ok i).2.2.2.1 d.val m).2.2
  refine ⟨if a = b then U else 0,?_⟩
  by_cases v : a = b <;> simp [baseEntry,II157.entry,scale,h,k,v,hU]
