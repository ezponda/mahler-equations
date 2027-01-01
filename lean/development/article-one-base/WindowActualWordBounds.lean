import WindowGeometricWords
import WindowAssignmentCosts
import WindowIsolationScale

/-! Quantitative sieve bounds for actual terms of the reindexed
coefficient, using the cap and the original seed exponents. -/
noncomputable section
namespace ArticleI.Manuscript.WindowRawArrays
open scoped Classical
open Finset Filter ArticleI.LabelledCoefficients

variable {S : Alphabet} {I : Type} [Fintype I] {G : ℕ} {a : I → S →₀ ℕ}
variable {L δ mesh C₁ : ℝ} {K₀ : ℕ}
variable {X Y : Type} {g : X ⊕ Y → Series} {e : ∀ j, WindowFactorExpansion (g j)}
variable {m : (X ⊕ Y) →₀ ℕ} {N n : ℕ}
variable {P : WindowBoxTag S G I → Polynomial ℤ}
variable {data : ∀ p : Outer e m N, CappedOuter e p (windowBoxPositions S G a δ mesh)
    (windowSmallPositions S G a δ mesh) (windowBoxSize S a L δ mesh) P}
variable (t : ActualWord data n)

theorem ActualWord.seed_degree_le (i : copies m) :
    t.2.val.seed i * dilateAt e t.1 i ≤ n := by
  have item := single_le_sum (s := (univ : Finset (copies m)))
    (f := fun i => t.2.val.seed i * dilateAt e t.1 i) (fun _ _ => Nat.zero_le _) (mem_univ i)
  exact (item.trans (Nat.le_add_left _ _)).trans_eq t.2.val.degree

theorem ActualWord.seed_le_cutoff (i : copies m)
    (pos : 0 < t.2.val.seed i) (bound : (n:ℝ) ≤ L^2) :
    (dilateAt e t.1 i : ℝ) ≤ L^2 :=
  (by exact_mod_cast (Nat.le_mul_of_pos_left _ pos).trans (t.seed_degree_le i) :
    (dilateAt e t.1 i : ℝ) ≤ n).trans bound

theorem ActualWord.impulseSeed (i : copies m) (impulse : seedAt e t.1 i = .impulse) :
    t.2.val.seed i = 1 := by
  have nz := t.2.val.nonzeroSeed i
  rw [impulse,IntegralSeedLabel.impulseCoefficients] at nz
  by_contra h
  exact nz (if_neg h)

theorem ActualWord.interiorSpeed
    (cover : TaggedCoverAt S G a L δ mesh C₁ K₀) (large : 1 < L)
    (δp : 0 < δ) (cp : 0 < C₁) (many : 2 ≤ S.card)
    (i : (data t.1).inside)
    (smooth : (seedAt e t.1 i.val).conductor.primeFactors ⊆ S)
    (dilateSmooth : (dilateAt e t.1 i.val).primeFactors ⊆ S) :
    (t.2.val.seed i.val : ℝ) ≤
      (((seedAt e t.1 i.val).conductor : ℝ) * (P ((data t.1).cover i)).natDegree) *
        C₁ * L^((S.card:ℝ)*δ) := by
  let d := data t.1
  let k := d.cover i
  let j : (windowBoxPositions S G a δ mesh) := ⟨k,(d.valid i).1⟩
  let s := dilateAt e t.1 i.val
  let f := (seedAt e t.1 i.val).conductor
  have sp : 0 < s := dilateAt_pos (e := e) (p := t.1) i.val
  have fp : 0 < f := (seedAt e t.1 i.val).conductor_pos
  have supp : (f*s).primeFactors ⊆ S := by
    rw [Nat.primeFactors_mul fp.ne' sp.ne']
    exact union_subset smooth dilateSmooth
  have ratio := cover.interiorRatioOfChoice large δp cp many (f*s) (Nat.mul_pos fp sp)
    supp k (d.valid i).1 (fun c hc div => d.least i _ (by
      simp only [mem_inter,windowSmallPositions,mem_filter,isSmallWindowBox]
      exact ⟨hc,hc,trivial⟩) div)
  have leaf : i ∈ (univ : Finset d.inside).filter (fun i => d.cover i = k) := by simp [k]
  have subt := single_le_sum (f := fun i : d.inside => t.2.val.seed i.val * dilateAt e t.1 i.val)
    (fun _ _ => Nat.zero_le _) leaf
  have cap := t.2.val.cap j
  have bound : t.2.val.seed i.val*s ≤ windowBoxSize S a L δ mesh k*(P k).natDegree := by
    refine subt.trans ((Nat.le_add_left _ (t.2.val.shift j * windowBoxSize S a L δ mesh k)).trans ?_)
    convert cap using 2
    apply sum_congr
    · ext x
      simp only [mem_filter,mem_univ,true_and]
      rfl
    · intro _ _
      rfl
  exact windowInteriorTaylorBound sp rfl bound ratio

theorem ActualWord.exteriorSpeed
    (cover : TaggedCoverAt S G a L δ mesh C₁ K₀) (large : 1 < L)
    (ρ C : ℝ) (i : copies m) (outside : i ∉ (data t.1).inside)
    (regular : seedAt e t.1 i ≠ .impulse)
    (smooth : (seedAt e t.1 i).conductor.primeFactors ⊆ S)
    (dilateSmooth : (dilateAt e t.1 i).primeFactors ⊆ S)
    (output : (n:ℝ) ≤ C*L^(1+ρ)) :
    (t.2.val.seed i : ℝ) ≤ (((seedAt e t.1 i).conductor:ℝ)*C)*L^(ρ+δ) := by
  let s := dilateAt e t.1 i
  let f := (seedAt e t.1 i).conductor
  have sp : 0 < s := dilateAt_pos (e := e) (p := t.1) i
  have fp : 0 < f := (seedAt e t.1 i).conductor_pos
  have support : (f*s).primeFactors ⊆ S := by
    rw [Nat.primeFactors_mul fp.ne' sp.ne']
    exact union_subset smooth dilateSmooth
  have exterior (k) (hk) : ¬ f*s ∣ windowBoxSize S a L δ mesh k :=
    fun div => outside (((data t.1).read i).mpr ⟨regular,k,hk,div⟩)
  have range : ((t.2.val.seed i*s:ℕ):ℝ) ≤ C*L^(1+ρ) :=
    (by exact_mod_cast t.seed_degree_le i : ((t.2.val.seed i*s:ℕ):ℝ) ≤ n).trans output
  exact cover.exteriorTaylorBound large ρ C f s _ fp sp support exterior range

/-- The extension of the original filter exponent function by zero
is valid CRT shift data on the whole tag type. -/
def ActualWord.shiftData (B NP : ℕ) (bounded : ∀ k ∈ windowBoxPositions S G a δ mesh, (P k).natDegree ≤ B)
    (crt : ∀ (z : S) k, k ∈ windowBoxPositions S G a δ mesh →
      ∀ c ∈ (P k).support, c ≠ 0 →
        let H := windowBoxSize S a L δ mesh k
        c*(H/z.val^H.factorization z.val) ≡ 1 [MOD z.val^(NP+1)]) :
    WindowShiftData a G L δ mesh NP B where
  degree := extendFilter a δ mesh t.2.val.shift
  filter := P
  present k pos := by
    by_contra absent
    simp [extendFilter,absent] at pos
  support k nz := by
    by_cases present : k ∈ windowBoxPositions S G a δ mesh
    · rw [show extendFilter a δ mesh t.2.val.shift k = t.2.val.shift ⟨k,present⟩ from
        extendFilter_on a δ mesh t.2.val.shift ⟨k,present⟩]
      exact Polynomial.mem_support_iff.mpr (t.2.val.nonzeroBox ⟨k,present⟩)
    · simp [extendFilter,present] at nz
  bounded k := by
    by_cases hk : k ∈ windowBoxPositions S G a δ mesh
    · rw [show extendFilter a δ mesh t.2.val.shift k = t.2.val.shift ⟨k,hk⟩ from
        extendFilter_on a δ mesh t.2.val.shift ⟨k,hk⟩]
      exact (Polynomial.le_natDegree_of_ne_zero (t.2.val.nonzeroBox ⟨k,hk⟩)).trans (bounded k hk)
    · simp [extendFilter,hk]
  residues := crt

end ArticleI.Manuscript.WindowRawArrays
