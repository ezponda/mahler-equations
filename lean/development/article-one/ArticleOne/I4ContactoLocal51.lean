import ArticleOne.I4ContactoTransfer51
open ArticleI Finset Real NumberField MvPolynomial
open scoped Classical
namespace I4Contacto
noncomputable section
variable {F : Type*} [NormedField F] {I : Type} {S : Alphabet} {f : I → Series}

theorem availableDense (hs : PrimeSet S) (sol : ∀ i, SolutionOn S (f i))
    (a : ∀ i, PrefixData S (f i)) {M₀ M H d J : ℕ} {c : ℝ} (hm : M₀ ≤ M)
    (pm : 0 < M) (gh : M^2 < H) (hi : H ≤ 4^M) (E : List ℤ)
    (ran : ∀ j∈E,0≤j∧j≤H) (nd : E.Nodup) (density : c*H ≤ ((M^2:ℕ):ℝ)*E.length)
    (sep : let T := shifted E (multipleSet S H M J (fun _ => True)) d
           ∀ i ∈ T, ∀ j ∈ T, i < j → i+M^2 < j) : Available51 hs a d J M₀ c H :=
  ⟨M,hm,gh,hi,E,ran,nd,density,⟨denseShifts hs sol a pm sep⟩⟩

def height51 (P : MvPolynomial I ℤ) := log (2+((P.support.sup (fun j => (P.coeff j).natAbs) : ℕ):ℝ))

theorem house51 (L : IntermediateField ℚ K) [NumberField L] (P : MvPolynomial I ℤ) :
    IntegralHouse L (MvPolynomial.map (Int.castRingHom K) P) (exp (height51 P)) := by
  intro j
  refine ⟨(P.coeff j: L),?_,isIntegral_intCast _,?_⟩
  · simp [coeff_map]
  intro σ
  have b : (P.coeff j).natAbs ≤ P.support.sup (fun i => (P.coeff i).natAbs) := by
    by_cases h : j ∈ P.support
    · exact le_sup (f := fun i => (P.coeff i).natAbs) h
    · simp [notMem_support_iff.mp h]
  unfold height51
  rw [exp_log (by positivity),map_intCast,Complex.norm_intCast]
  have z : ((P.coeff j).natAbs:ℝ) ≤ ((P.support.sup (fun i => (P.coeff i).natAbs):ℕ):ℝ) := by exact_mod_cast b
  rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs] at z
  linarith

variable {L : IntermediateField ℚ K} [NumberField L] {φ : K →+* F} {y : I → F}
    {u start : ℕ} {k C B β : ℝ} {av : ℕ → Prop}

theorem Bound51.integer51 (bound : Bound51 L φ y u k C av)
    (pk : 1 ≤ k) (pc : 0 < C) (pb : 0 ≤ B) (pa : 0 ≤ β)
    (scales : ∀ m : ℕ, start ≤ m → ∃ H, av H ∧ 0 < H ∧
      (m:ℝ) ≤ log H ∧ log H ≤ m+B*(log m)^β)
    (P : MvPolynomial I ℤ) (nz : P ≠ 0) (deg : P.totalDegree ≤ u)
    (l : log k+1 ≤ log (height51 P)) (l' : log 2 ≤ log (log (height51 P)))
    (th : start ≤ ⌈log (k*height51 P)⌉₊) :
    exp (-(C*k*exp 1*height51 P*exp ((B*2^β)*(log (log (height51 P)))^β))) ≤
      ‖eval₂Hom (Int.castRingHom F) y P‖ := by
  have inj := MvPolynomial.map_injective (σ := I) (Int.castRingHom K) (by exact Int.cast_injective)
  have ne : MvPolynomial.map (Int.castRingHom K) P ≠ 0 := by
    intro h
    exact nz (inj (h.trans (map_zero _).symm))
  have de : (MvPolynomial.map (Int.castRingHom K) P).totalDegree ≤ u :=
    le_trans (Finset.sup_mono (support_map_subset _ _)) deg
  have hp : 0 < height51 P := by unfold height51; apply log_pos; exact lt_of_lt_of_le (by norm_num : (1:ℝ)<2) (le_add_of_nonneg_right (by positivity))
  have h := bound.local51 pk pc pb pa scales _ ne de (house51 L P) hp l l' th
  rw [eval₂Hom_map_hom,Subsingleton.elim (φ.comp (Int.castRingHom K)) (Int.castRingHom F)] at h
  exact h
