import ArticleOne.I4BaseExclude
import ArticleOne.I4DispersaAsym
import ArticleOne.I4BaseCuts
import ArticleOne.I4ContactoIntegralBasis
import ArticleOne.I4DispersaSame
import ArticleOne.I4DispersaSeries
noncomputable section
namespace I4Dispersa
open Finset
open NumberField Real MvPolynomial
open scoped Classical NumberField
namespace Boxes
variable {K : Type} [Field K] [NumberField K] {R d : ℕ}

open I4Base.Reduction
variable {H m D : ℕ} [NeZero m] {α : K} {C : ℝ}

open ArticleI Asymptotics Filter
variable {S : Alphabet} {p₀ : ℕ}

variable {ι : Type} [Fintype ι] {B : ι → MvPowerSeries S K}

def Witness (P : SectionBasis B m d) (H D u : ℕ) (α : K) (β : ι → K)
    (A ε C₂ E b : ℝ) :=
  ∃ q : ℕ, 0 < q ∧ ((q^u:ℕ):ℝ) ≤ exp E ∧
    ∀ (F : MvPolynomial ι K) (h : ℝ), F ≠ 0 → F.totalDegree ≤ u → h ≤ H/A →
    (∀ i ∈ F.support, IntegralHouse (F.coeff i) h) →
    Exact P.res H (degree A u P.R) F.totalDegree D α (ε*m) (C₂*H-h+b)
      (transformed q u (shift B (lowerCut H m) α β) P.J F)

theorem eventualExact [Nonempty ι] (w : Model B) (hs : PrimeSet S) (s : Scheme S p₀)
    (β : ι → K) (k : Costs K) (dp : 0 < D) (dc : (D:ℝ) ≤ C) (al : Sized ((D:K)*α) C)
    {A ε C₂ : ℝ} (a : 1 ≤ A) (ep : 0 < ε) (cp : 0 ≤ C₂) (cl : log C < C₂)
    (g : 4*dim K*(C₂+1)/ε < A) (u : ℕ) :
    ∃ E : ℕ → ℝ, E =o[atTop] (fun H => (H:ℝ)) ∧ ∀ᶠ H in atTop,
      ∀ [NeZero (s.m H)] (P : SectionBasis B (s.m H) w.d),
        Witness P H D u α β A ε C₂ (E H) (k.B+log 2) := by
  have ap : 0 < A := by linarith
  obtain ⟨E,eo,wh⟩ := shiftW w hs s α β u
  obtain ⟨f,fo,fm⟩ := upperM s (Fintype.card ι) u ap.le
  let c := k.B+log 2+log (2*k.Z+1)
  have co : (fun _ : ℕ => c) =o[atTop] (fun H => (H:ℝ)) :=
    tinyLittle s (tinyConst (growNat s) c) (fun _ => by
      unfold c
      have := k.zp
      exact add_nonneg (add_nonneg k.bp (log_nonneg (by norm_num))) (log_nonneg (by linarith)))
  have po := (((mLittle s).const_mul_left ε).add fo).add
    (Real.isLittleO_log_id_atTop.comp_tendsto (tendsto_natCast_atTop_atTop (R:=ℝ)))
  refine ⟨E,eo,?_⟩
  filter_upwards [po.def (sub_pos.mpr cl),((eo.add fo).add co).def (one_div_pos.mpr ap),
    (mLittle s).def one_pos,eventually_ge_atTop (1:ℕ)] with H l z mh hp
  intro inst P
  obtain ⟨q,pq,qb,b⟩ := wh H P
  refine ⟨q,pq,qb,?_⟩
  intro F h nz hu hh ha
  obtain ⟨de,ne,bw,_⟩ := b F h nz hu ha
  have r : 1 ≤ P.R := by
    obtain ⟨i⟩ := ‹Nonempty ι›
    by_contra! h
    exact P.full.ne_zero i (by funext j; exact False.elim (by have := j.isLt; omega))
  have ud : u ≤ degree A u P.R := by
    have rr : 1 ≤ (P.R:ℝ) := by exact_mod_cast r
    have t : (u:ℝ) ≤ A*u*P.R := by
      nlinarith [mul_le_mul_of_nonneg_right a (Nat.cast_nonneg (α:=ℝ) u),
        mul_le_mul_of_nonneg_left rr (show 0 ≤ A*u by positivity)]
    exact Nat.cast_le.mp (t.trans (Nat.le_ceil _))
  have pe : 0 ≤ E H := Real.one_le_exp_iff.mp
    ((show (1:ℝ) ≤ ((q^u:ℕ):ℝ) by exact_mod_cast Nat.one_le_pow u q pq).trans qb)
  simp only [Real.norm_eq_abs,Nat.abs_cast,one_mul] at mh l z
  have ml : s.m H ≤ H := by exact_mod_cast mh
  have f' := fm H P.R P.count
  rw [← add_assoc]
  apply collide k P.res dp dc al ap ep cp g hh hu ml rfl (hu.trans ud) pe _ _ _ ne de bw
  · have j := idxLog H (s.m H) _ hp f'
    change |ε*(s.m H:ℝ)+f H+log H| ≤ (C₂-log C)*H at l
    linarith [(le_abs_self _).trans l]
  · change |E H+f H+c| ≤ 1/A*H at z
    have y := (le_abs_self _).trans z
    unfold c at y
    rw [div_eq_mul_inv] at y ⊢
    linarith
end Boxes
end I4Dispersa
