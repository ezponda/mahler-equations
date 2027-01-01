import ArticleOne.I4BaseExclude
import ArticleOne.I4DispersaHouse
import ArticleOne.I4DispersaSeries
noncomputable section
namespace I4Dispersa
open Finset
open NumberField Real I4Base.Reduction ArticleI MvPowerSeries
open scoped NumberField Classical
variable {F ι : Type} [Field F] [NumberField F] [Fintype ι] {S : Alphabet}
    {B : ι → MvPowerSeries S F} {m d : ℕ}

def JCost (F : Type) [Field F] [NumberField F] (r L : ℝ) :=
  (nEmb F + (1:ℝ))*(r*(r+L))

theorem SectionBasis.jBound (P : SectionBasis B m d) (c : F) (hc : c ≠ 0)
    (L : ℝ) (hl : 0 ≤ L)
    (h : ∀ i j, IntegralHouse (c * coeff (P.row j) (B i)) L) :
    Nonempty (DenHouse (fun x : ι × Fin P.R => P.J x.1 x.2) (JCost F P.R L)) := by
  have entry (i j) : IntegralHouse (c * P.mat i j) L := by
    change IntegralHouse (c * (if (index S (P.row i) : ZMod m) = P.res j then
      coeff (P.row i) (B (P.src j)) else 0)) L
    split
    · exact h _ _
    · exact ⟨0,by simp,fun τ => by simpa using (exp_pos L).le⟩
  let r := Fintype.card (Fin P.R)
  have dn : (c • P.mat).det ≠ 0 := by
    rw [Matrix.det_smul]
    exact mul_ne_zero (pow_ne_zero _ hc) P.det
  unfold JCost
  rw [← show (r:ℝ) = (P.R:ℝ) by simp [r]]
  apply commonQuotient (by positivity) dn (detIntegral _ L entry)
  rintro ⟨i,j⟩
  change IntegralHouse ((c • P.mat).det * P.J i j) _
  rw [Matrix.det_smul,mul_assoc,P.cramer,← Matrix.det_smul]
  apply detIntegral
  intro u v
  rw [Matrix.smul_apply,smul_eq_mul,Matrix.updateCol_apply]
  split
  · exact h _ _
  · exact entry _ _

theorem modelEntries (w : Model B) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ n : ℕ, ∃ c : F, c ≠ 0 ∧
      ∀ i t, size t < n → IntegralHouse (c * coeff t (B i)) ((n:ℝ)*log C) := by
  obtain ⟨u,C,cp,h⟩ := presentation w.ha w.D w.hd w.C
    (fun i => (w.num i).imp fun _ h => h.2)
  refine ⟨C,cp,fun n => ⟨((w.a:F)^u)^n,pow_ne_zero _ (pow_ne_zero _ (Nat.cast_ne_zero.mpr w.ha.ne')),?_⟩⟩
  intro i t ht
  obtain ⟨y,eq,bd⟩ := h i n t ht
  refine ⟨y,?_,?_⟩
  · rw [← w.link i,coeff_map]
    have e := congrArg (into F w.ha) eq
    rw [map_mul,map_pow,map_pow,map_natCast,intoInt] at e
    exact e.symm
  · rw [Real.exp_nat_mul,Real.exp_log (by linarith)]
    exact bd
end I4Dispersa
