import Core.Certificate181
import Core.Finish181
import Core.Rows181
noncomputable section
namespace II181
open II105 II106 II107 II108 Finset Filter
open scoped Classical NumberField
variable {K Ω : Type} [Field K] [CharZero K] [NormedField Ω] [Algebra K Ω] {l q : ℕ} [Fact l.Prime]
    {I : Type} {G : I → Type} {t : Data l q I G} {N : I → Set (K × K)}
    {α : K} {H : ℕ}
variable [CompleteSpace Ω] {p : ℕ} [Fact p.Prime] [NormedAlgebra ℚ_[p] Ω] [IsUltrametricDist Ω]
variable (F : ∀ b : Block N, G b.1 → Germ K) [Algebra.IsAlgebraic ℚ K]

section
variable (s : Finset (Good t N α H))

section
variable (act : active t N) (hq : 2 ≤ q) (hl : Nat.Coprime q l)
theorem step (F : ∀ b : Block N, G b.1 → Germ K)
    (sol : ∀ b g, solves t b.1 b.2.val g (F b g)) (hz : ‖algebraMap K Ω α‖ < 1) :
    (tower s act hq hl).Step (fun k u => II181.valAt N Ω α F k u.val) H := by
  intro k i
  let R := row t N α (H+k) (idx s k i).val
  let V := II181.valAt (q := q) N Ω α F (H+k+1)
  let e := fun j => (idx s (k+1) j).val
  have ei : Function.Injective e := fun _ _ he => (idx s (k+1)).injective (Subtype.ext he)
  change II181.valAt N Ω α F (H+k) (idx s k i).val =
    algebraMap K Ω R.1 + ∑ j, algebraMap K Ω (R.2 (e j)) * II181.valAt N Ω α F (H+(k+1)) (e j)
  rw [II181.rowIdentity t N α F sol hq hl hz]
  change rowValue R V = _
  unfold rowValue Finsupp.sum
  congr 1
  let f := fun u => algebraMap K Ω (R.2 u) * V u
  change (∑ u ∈ R.2.support, f u) = ∑ j, f (e j)
  rw [← Finset.sum_image ei.injOn]
  apply Finset.sum_subset
  · intro u hu
    obtain ⟨j,hj⟩ := cover s k i u (Finsupp.mem_support_iff.mp hu)
    exact mem_image.mpr ⟨j,mem_univ _,hj⟩
  · intro u _ hu
    simp [f,Finsupp.notMem_support_iff.mp hu]

end
end
include p in
theorem build (act : active t N) (hq : 2 ≤ q) (hl : Nat.Coprime q l)
    (ha : 0 < ‖algebraMap K Ω α‖) (hz : ‖algebraMap K Ω α‖ < 1)
    (sol : ∀ b g, solves t b.1 b.2.val g (F b g))
    (contact : Cor312 q N F) : II181.Build t N Ω α F := by
  intro H V s
  refine ⟨tower s act hq hl,II181.step s act hq hl F sol hz,initial s act hq hl,fun P hn => ?_⟩
  have ar := II181.arithmetic43 s F act hq hl hz sol II109.height P hn
  exact II181.certify (p:=p) s F act hq hl sol ha hz (zoneContact s F contact) P hn
    (prepare s F act hq hl P hn ar)

open A152
variable {L C : Type} [NormedField L] [Field C] [IsAlgClosed C] [CharP C l]
    [NormedAlgebra ℚ_[l] L] [IsAlgClosure ℚ_[l] L] [Algebra (ZMod l) C]
    [Algebra.IsAlgebraic (ZMod l) C] [IsAlgClosed K] [∀ i, Nonempty (G i)]
include p in
theorem finiteMain (t : Data l q I G) (N : I → Set (K × K))
    (j : K →+* L) (α : K) (hK : ∀ t, KollarStatement C (Option (Fin t)))
    (hU : ∀ t, HilbertUpperStatement C (Option (Fin t)))
    (hL : ∀ t, HilbertLowerStatement C (Option (Fin t))) :
    II181.Main t N Ω C L j α := by
  apply II181.finish t N Ω C L j α (fun E _ _ => II180.criterion (r:=p))
  intro hq hl test ha hz perm f sol
  obtain ⟨w⟩ := II155.setup C hq
  exact build (p:=p) f (activeOfTests t j test perm) hq hl ha hz sol
    (II174.cor174 t j N f hq hl test w perm sol hK hU hL)

theorem infiniteMain [Algebra K ℂ] (t : Data l q I G) (N : I → Set (K × K))
    (j : K →+* L) (α : K) (hK : ∀ t, KollarStatement C (Option (Fin t)))
    (hU : ∀ t, HilbertUpperStatement C (Option (Fin t)))
    (hL : ∀ t, HilbertLowerStatement C (Option (Fin t))) :
    II181.Main t N ℂ C L j α :=
  II174.main174 t N j α hK hU hL
end II181
