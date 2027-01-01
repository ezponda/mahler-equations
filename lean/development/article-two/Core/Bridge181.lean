import Core.Defs181
noncomputable section
namespace II181
section
open II105 MvPolynomial Filter
open scoped NumberField Classical
variable {K C : Type} [Field K] {Ω : Type} [NormedField Ω] [Algebra K Ω]
def certified (T : Tower K C) (value : ℕ → C → Ω) (h q : ℕ)
    (P : MvPolynomial (Fin (T.size 0)) K) :=
  ∃ (E : Type) (_ : Field E) (_ : NumberField E) (ι : E →+* K) (α : E)
    (Z : ∀ k, Fin (T.size k) → PowerSeries E) (A : ℝ),
    let σ := (algebraMap K Ω).comp ι
    0 < A ∧ 0 < ‖σ α‖ ∧ ‖σ α‖ < 1 ∧
    (∃ p : Polynomial ℝ, ∀ᶠ k in atTop, (T.size k : ℝ) ≤ p.eval (k:ℝ)) ∧
    (∀ᶠ k in atTop, ∀ i (z : Ω), ‖z‖ < 1 →
      Summable (fun n : ℕ => ‖σ (PowerSeries.coeff n (Z k i)) * z^n‖)) ∧
    ContactInput T.size Z ∧ CoefficientInput T.size Z ∧
    (∀ᶠ k in atTop, T.tuple value h k = fun i => II180.sumValue σ (σ α ^ q^k) (Z k i)) ∧
    ∀ᶠ k in atTop, ∃ W : MvPolynomial (Fin (T.size k)) (𝓞 E),
      W ≠ 0 ∧ W.totalDegree = (T.push P k).totalDegree ∧
      (∀ m, ∀ τ : E →+* ℂ, ‖τ (W.coeff m : E)‖ ≤ Real.exp (Real.exp (A*k))) ∧
      ∃ a : K, MvPolynomial.map (ι.comp (algebraMap (𝓞 E) E)) W =
        MvPolynomial.C a * T.push P k

theorem bridge (value : ℕ → C → Ω) (h q : ℕ) (hq : 2 ≤ q)
    (criterion : ∀ (E : Type) [Field E] [NumberField E] (α : E) (σ : E →+* Ω) t Z,
      II180.LocalCriterion q α σ t Z)
    (build : ∀ s : Finset C, ∃ T : Tower K C, T.Step value h ∧ Set.range (T.index 0) = ↑s ∧
      ∀ P : MvPolynomial (Fin (T.size 0)) K, P ≠ 0 → certified T value h q P) :
    AlgebraicIndependent K (value h) := by
  apply algebraicIndependent_of_finite_type
  intro s hs
  obtain ⟨T,step,cover,cert⟩ := build hs.toFinset
  have hh : AlgebraicIndependent K (T.tuple value h 0) := by
    rw [algebraicIndependent_iff]
    intro P rel
    by_contra pn
    have dpos : 0 < P.totalDegree := by
      by_contra! hz
      have ee := totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero hz)
      rw [ee,aeval_C] at rel
      exact pn (by rw [ee, (FaithfulSMul.algebraMap_injective K Ω).eq_iff' (map_zero _) |>.mp rel, map_zero])
    obtain ⟨E,fieldE,numE,ι,α,Z,A,hA,lo,hi,size,conv,ct,cf,ev,clear⟩ := cert P pn
    apply criterion E α ((algebraMap K Ω).comp ι) T.size Z hq lo hi size conv ct cf _ A dpos hA
    filter_upwards [ev,clear] with k ek ck
    obtain ⟨W,wn,de,sm,a,hw⟩ := ck
    refine ⟨W,wn,de.trans (tower_degree T P k).1,sm,?_⟩
    rw [← tower_evaluation T value h step P k] at rel
    have hz := congrArg (aeval (T.tuple value h k)) hw
    rw [map_mul,rel,mul_zero,aeval_def,eval₂_eq_eval_map,MvPolynomial.map_map,ek] at hz
    rw [eval₂_eq_eval_map]
    exact hz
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

end

open II105 II106 II107 Filter Finset
open scoped Classical
variable {K : Type} [Field K] [CharZero K] {l q : ℕ} [Fact l.Prime]
    {I : Type} {G : I → Type} (t : Data l q I G)
    (N : I → Set (K × K))
variable (Ω : Type) [NormedField Ω] [Algebra K Ω]
def Build (α : K) (F : ∀ b : Block N, G b.1 → Germ K) :=
  ∀ H : ℕ, let V := fun k (u : Good t N α H) => valAt N Ω α F k u.val
           ∀ s : Finset (Good t N α H), ∃ T : Tower K (Good t N α H),
             T.Step V H ∧ Set.range (T.index 0) = ↑s ∧
             ∀ P : MvPolynomial (Fin (T.size 0)) K, P ≠ 0 → certified T V H q P

end II181
