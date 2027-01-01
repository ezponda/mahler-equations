import Core.Transport
import Core.Degree
import Mathlib.Order.Filter.AtTopBot.Basic

noncomputable section
namespace II105
open MvPolynomial Finset Filter
open scoped Matrix Classical

variable {K L C : Type*} [Field K] [Field L] [Algebra K L]

/-- Relation transport through the merged finite tuples of §4.5.
The rows of each matrix are indexed by the preceding tuple. -/
structure Tower (K C : Type*) [Field K] where
  size : ℕ → ℕ
  index : ∀ k, Fin (size k) ↪ C
  constants : ∀ k, Fin (size k) → K
  matrix : ∀ k, Matrix (Fin (size k)) (Fin (size (k+1))) K
  rank_eq : ∀ k, (matrix k).rank = size k

def Tower.tuple (T : Tower K C) (value : ℕ → C → L) (h k : ℕ) :
    Fin (T.size k) → L := value (h+k) ∘ T.index k

def Tower.Step (T : Tower K C) (value : ℕ → C → L) (h : ℕ) : Prop :=
  ∀ k, AffineFormula (T.matrix k) (T.constants k) (T.tuple value h k) (T.tuple value h (k+1))

def Tower.push (T : Tower K C) (P : MvPolynomial (Fin (T.size 0)) K) :
    (k : ℕ) → MvPolynomial (Fin (T.size k)) K
  | 0 => P
  | k+1 => aeval (linearForm (T.matrix k) (T.constants k)) (T.push P k)

theorem tower_degree (T : Tower K C) (P : MvPolynomial (Fin (T.size 0)) K)
    (k : ℕ) : (T.push P k).totalDegree = P.totalDegree ∧ (T.push P k = 0 ↔ P = 0) := by
  induction k with
  | zero => simp [Tower.push]
  | succ k ih =>
    obtain ⟨a,b⟩ := affinePreservesDegree (T.matrix k) (T.constants k)
      (by simpa using T.rank_eq k) (T.push P k)
    exact ⟨a.trans ih.1,b.trans ih.2⟩

theorem tower_evaluation (T : Tower K C) (value : ℕ → C → L) (h : ℕ)
    (step : T.Step value h) (P : MvPolynomial (Fin (T.size 0)) K)
    (k : ℕ) : aeval (T.tuple value h k) (T.push P k) = aeval (T.tuple value h 0) P := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have eq : (aeval (T.tuple value h (k+1))).comp
        (aeval (linearForm (T.matrix k) (T.constants k))) = aeval (T.tuple value h k) := by
      apply MvPolynomial.algHom_ext
      intro i
      simpa [linearForm,map_add,map_sum,map_mul] using (step k i).symm
    exact (DFunLike.congr_fun eq (T.push P k)).trans ih

/-- Arithmetic boundary: small is the coefficient bound and integrality
after clearing over a fixed number field. Both assertions refer to the
same tuple at the same depth. This interface leaves those bounds as input. -/
theorem independentOfTowers (value : ℕ → C → L) (h : ℕ)
    (small : ∀ (T : Tower K C) k, MvPolynomial (Fin (T.size k)) K → Prop)
    (tower : ∀ s : Finset C, ∃ T : Tower K C, T.Step value h ∧ Set.range (T.index 0) = ↑s)
    (clear : ∀ (T : Tower K C), T.Step value h →
      ∀ P : MvPolynomial (Fin (T.size 0)) K, P ≠ 0 →
        ∀ᶠ k in atTop, ∃ W : MvPolynomial (Fin (T.size k)) K,
          W ≠ 0 ∧ W.totalDegree = (T.push P k).totalDegree ∧ small T k W ∧
          ∃ a : K, W = MvPolynomial.C a * T.push P k)
    (arith : ∀ (T : Tower K C), T.Step value h → ∀ u > 0,
      ¬ (∀ᶠ k in atTop, ∃ W : MvPolynomial (Fin (T.size k)) K,
          W ≠ 0 ∧ W.totalDegree = u ∧ small T k W ∧ aeval (T.tuple value h k) W = 0)) :
    AlgebraicIndependent K (value h) := by
  apply algebraicIndependent_of_finite_type
  intro s hs
  obtain ⟨T,step,cover⟩ := tower hs.toFinset
  have hh : AlgebraicIndependent K (T.tuple value h 0) := by
    rw [algebraicIndependent_iff]
    intro P rel
    by_contra pn
    have dpos : 0 < P.totalDegree := by
      by_contra! hz
      have ee := totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero hz)
      rw [ee,aeval_C] at rel
      exact pn (by rw [ee, (FaithfulSMul.algebraMap_injective K L).eq_iff' (map_zero _) |>.mp rel,
        map_zero])
    apply arith T step _ dpos
    filter_upwards [clear T step P pn] with k hk
    obtain ⟨W,wn,de,sm,a,hw⟩ := hk
    rw [← tower_evaluation T value h step P k] at rel
    exact ⟨W,wn,de.trans (tower_degree T P k).1,sm,by rw [hw,map_mul,rel,mul_zero]⟩
  have hcover : Set.range (T.index 0) = s := by simpa using cover
  have available (i : s) : ∃ n, T.index 0 n = i.val := by exact hcover.symm ▸ i.property
  let f (i : s) : Fin (T.size 0) := Classical.choose (available i)
  have f_eq (i : s) : T.index 0 (f i) = i.val := Classical.choose_spec (available i)
  have fi : Function.Injective f := by
    intro x y he
    exact Subtype.ext ((f_eq x).symm.trans ((congrArg (T.index 0) he).trans (f_eq y)))
  have eq : (fun i : s => value h i.val) = T.tuple value h 0 ∘ f := by
    funext i
    simp [Tower.tuple,f_eq,Function.comp_def]
  rw [eq]
  exact hh.comp f fi

/-- Conditional composition of both branches of the Main Theorem.
The geometric contact theorem and the arithmetic criterion enter through
separate interfaces. There is no independence assumption on the values. -/
theorem conditionalMain (value : ℕ → C → L) (pivot : ℕ → Prop)
    (small : ∀ (T : Tower K C) k, MvPolynomial (Fin (T.size k)) K → Prop)
    (tower : ∀ h, pivot h → ∀ s : Finset C,
      ∃ T : Tower K C, T.Step value h ∧ Set.range (T.index 0) = ↑s)
    (clear : ∀ h, pivot h → ∀ (T : Tower K C), T.Step value h →
      ∀ P : MvPolynomial (Fin (T.size 0)) K, P ≠ 0 →
        ∀ᶠ k in atTop, ∃ W : MvPolynomial (Fin (T.size k)) K,
          W ≠ 0 ∧ W.totalDegree = (T.push P k).totalDegree ∧ small T k W ∧
          ∃ a : K, W = MvPolynomial.C a * T.push P k)
    (arith : ∀ h, pivot h → ∀ (T : Tower K C), T.Step value h → ∀ u > 0,
      ¬ (∀ᶠ k in atTop, ∃ W : MvPolynomial (Fin (T.size k)) K,
          W ≠ 0 ∧ W.totalDegree = u ∧ small T k W ∧ aeval (T.tuple value h k) W = 0))
    (s : ℕ → C → AffineRow K C)
    (step : ∀ h i, value h i = rowValue (s h i) (value (h+1)))
    (depth : ∀ h : ℕ, ∃ H ≥ h, pivot H) :
    (∀ h, pivot h → AlgebraicIndependent K (value h)) ∧
    ∀ (I : Type) [Fintype I] (level : I → ℕ) (coord : I → C),
      TerminalConclusion (K := K) pivot value (fun i => value (level i) (coord i)) level := by
  have indep h hp := independentOfTowers value h small (tower h hp) (clear h hp) (arith h hp)
  exact ⟨indep,fun _ _ => closeTerminal value s step pivot indep depth⟩

end II105
