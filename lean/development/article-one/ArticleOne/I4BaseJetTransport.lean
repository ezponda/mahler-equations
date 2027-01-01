import ArticleOne.I4BaseOperatorJets

noncomputable section
namespace I4Base.JetTransport
open ArticleI ArticleI.Manuscript MvPolynomial Finset
open scoped Classical
variable {J : Type}

def stepPolynomials (d : J → ℕ) (p : J → J) (a b : J → K) (i : J) : MvPolynomial J K :=
  C (a i) * X i + if d (p i) < d i then C (b i) * X (p i) else 0

theorem stepLeft (d : J → ℕ) (p : J → J) (a b : J → K) (nz : ∀ i, a i ≠ 0) :
    (aeval (back d p a b)).comp (aeval (stepPolynomials d p a b)) =
      AlgHom.id K (MvPolynomial J K) := by
  apply algHom_ext
  intro i
  rw [AlgHom.comp_apply,aeval_X,AlgHom.id_apply]
  unfold stepPolynomials
  rw [map_add,map_mul,aeval_C,algebraMap_eq,aeval_X,back]
  by_cases h : d (p i) < d i
  · rw [dite_eq_left h,ite_eq_left h,map_mul,aeval_C,algebraMap_eq,aeval_X,← mul_assoc,← map_mul,
      mul_inv_cancel₀ (nz i),map_one,one_mul,sub_add_cancel]
  · rw [dite_eq_right h,ite_eq_right h,map_zero,add_zero,← mul_assoc,← map_mul,
      mul_inv_cancel₀ (nz i),map_one,one_mul]

theorem stepRight (d : J → ℕ) (p : J → J) (a b : J → K) (nz : ∀ i, a i ≠ 0) :
    (aeval (stepPolynomials d p a b)).comp (aeval (back d p a b)) =
      AlgHom.id K (MvPolynomial J K) := by
  apply algHom_ext
  intro i
  rw [AlgHom.comp_apply,aeval_X,AlgHom.id_apply]
  generalize he : d i = n
  induction n using Nat.strong_induction_on generalizing i with
  | h n ih =>
    rw [back]
    by_cases h : d (p i) < d i
    · have h' := ih (d (p i)) (he ▸ h) (p i) rfl
      rw [dite_eq_left h,map_mul,aeval_C,algebraMap_eq,map_sub,aeval_X,map_mul,aeval_C,algebraMap_eq,h']
      rw [stepPolynomials,ite_eq_left h,add_sub_cancel_right,← mul_assoc,← map_mul,
        inv_mul_cancel₀ (nz i),map_one,one_mul]
    · rw [dite_eq_right h,map_mul,aeval_C,algebraMap_eq,aeval_X,stepPolynomials,ite_eq_right h,
        add_zero,← mul_assoc,← map_mul,inv_mul_cancel₀ (nz i),map_one,one_mul]

def stepEquiv (d : J → ℕ) (p : J → J) (a b : J → K) (nz : ∀ i, a i ≠ 0) :
    MvPolynomial J K ≃ₐ[K] MvPolynomial J K :=
  AlgEquiv.ofAlgHom (aeval (stepPolynomials d p a b)) (aeval (back d p a b))
    (stepRight d p a b nz) (stepLeft d p a b nz)

theorem stepEvaluation (d : J → ℕ) (p : J → J) (a b : J → K) (nz : ∀ i, a i ≠ 0)
    {y z : J → ℂ}
    (h : ∀ i, z i = embed (a i) * y i +
      if d (p i) < d i then embed (b i) * y (p i) else 0) :
    (aeval y : MvPolynomial J K →ₐ[K] ℂ).comp (stepEquiv d p a b nz).toAlgHom = aeval z := by
  apply algHom_ext
  intro i
  rw [AlgHom.comp_apply,aeval_X]
  change aeval y (aeval (stepPolynomials d p a b) (X i)) = z i
  rw [aeval_X,h,stepPolynomials]
  split <;> simp [embed]

theorem fieldsOfEquiv {y z : J → ℂ} (e : MvPolynomial J K ≃ₐ[K] MvPolynomial J K)
    (eq : (aeval y : MvPolynomial J K →ₐ[K] ℂ).comp e.toAlgHom = aeval z) :
    IntermediateField.adjoin K (Set.range z) = IntermediateField.adjoin K (Set.range y) := by
  have one {u v : J → ℂ} (F : MvPolynomial J K →ₐ[K] MvPolynomial J K)
      (h : (aeval u : MvPolynomial J K →ₐ[K] ℂ).comp F = aeval v) :
      IntermediateField.adjoin K (Set.range v) ≤ IntermediateField.adjoin K (Set.range u) := by
    apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨j,rfl⟩
    have ej := DFunLike.congr_fun h (X j)
    rw [AlgHom.comp_apply,aeval_X] at ej
    rw [← ej]
    have mem : aeval u (F (X j)) ∈ Algebra.adjoin K (Set.range u) := by
      rw [← aeval_range]
      exact ⟨_,rfl⟩
    exact (Algebra.adjoin_le (S := (IntermediateField.adjoin K (Set.range u)).toSubalgebra)
      (IntermediateField.subset_adjoin K _)) mem
  apply le_antisymm (one e.toAlgHom eq)
  apply one e.symm.toAlgHom
  rw [← eq,AlgHom.comp_assoc]
  simp

theorem idealOfEquiv {y z : J → ℂ} (e : MvPolynomial J K ≃ₐ[K] MvPolynomial J K)
    (eq : (aeval y : MvPolynomial J K →ₐ[K] ℂ).comp e.toAlgHom = aeval z) :
    RingHom.ker (aeval z : MvPolynomial J K →ₐ[K] ℂ).toRingHom =
      Ideal.comap e.toAlgHom.toRingHom (RingHom.ker (aeval y : MvPolynomial J K →ₐ[K] ℂ).toRingHom) := by
  rw [← eq]
  rfl

abbrev Initial (m : J → ℕ) := Σ j : J, Fin (m j)

def pred {m : J → ℕ} (u : Initial m) : Initial m :=
  ⟨u.1, ⟨u.2.val-1, by omega⟩⟩

abbrev order {m : J → ℕ} (u : Initial m) : ℕ := u.2.val

def mixedSeries {m : J → ℕ} (r : ℕ) (f : J → Series) (u : Initial m) : Series :=
  weighted r (order u) (f u.1)

theorem mixedStep {m : J → ℕ} (r : ℕ) (f : J → Series) (u : Initial m) :
    mixedSeries (r+1) f u = mixedSeries r f u +
      if r < order u then (-(r:K)) • mixedSeries r f (pred u) else 0 := by
  unfold mixedSeries
  rw [weighted_next]
  rfl

theorem mixedEvaluation {m : J → ℕ} (f : J → Series) (conv : ∀ j k, Converges (euler k (f j)))
    (x : K) (hx : InDisc x) (r : ℕ) :
    let y := fun u : Initial m => germ (euler (order u) (f u.1)) (embed x)
    ∃ (e : MvPolynomial (Initial m) K ≃ₐ[K] MvPolynomial (Initial m) K) (z : Initial m → ℂ),
      Values (mixedSeries r f) x z ∧
        (aeval y : MvPolynomial (Initial m) K →ₐ[K] ℂ).comp e.toAlgHom = aeval z := by
  dsimp only
  induction r with
  | zero =>
    refine ⟨AlgEquiv.refl,fun u => germ (euler (order u) (f u.1)) (embed x),?_,?_⟩
    · intro u
      rw [mixedSeries,weighted_zero]
      exact (conv u.1 (order u) _ hx.2).of_norm.hasSum
    · apply algHom_ext
      intro i
      simp
  | succ r ih =>
    obtain ⟨e,z,vals,ev⟩ := ih
    let b (u : Initial m) : K := if r < order u then -(r:K) else 0
    let w (u : Initial m) := z u + if r < order u then embed (-(r:K)) * z (pred u) else 0
    let T := stepEquiv order pred (fun _ : Initial m => 1) b (fun _ => one_ne_zero)
    refine ⟨T.trans e,w,?_,?_⟩
    · intro u
      rw [mixedStep]
      by_cases h : r < order u
      · rw [ite_eq_left h]
        have sum := (vals u).add ((vals (pred u)).mul_left (embed (-(r:K))))
        have eq : term (mixedSeries r f u + (-(r:K)) • mixedSeries r f (pred u)) (embed x) =
            fun n => term (mixedSeries r f u) (embed x) n +
              embed (-(r:K)) * term (mixedSeries r f (pred u)) (embed x) n := by
          funext n
          simp only [term,map_add,map_smul,smul_eq_mul,map_mul,add_mul,mul_assoc]
        rw [eq]
        simpa only [w,ite_eq_left h] using sum
      · simpa only [ite_eq_right h,add_zero,w] using vals u
    · change (aeval (fun u : Initial m => germ (euler (order u) (f u.1)) (embed x)) :
        MvPolynomial (Initial m) K →ₐ[K] ℂ).comp (e.toAlgHom.comp T.toAlgHom) = aeval w
      rw [← AlgHom.comp_assoc,ev]
      apply stepEvaluation
      intro u
      by_cases h : r < order u
      · have d : order (pred u) < order u := by
          change order u - 1 < order u
          omega
        simp [w,b,h,d]
      · simp [w,b,h]

def ordinaryValue {m : J → ℕ} (f : J → Series) (x : K) (u : Initial m) :=
  iteratedDeriv (order u) (germ (f u.1)) (embed x)

def eulerValue {m : J → ℕ} (f : J → Series) (x : K) (u : Initial m) :=
  germ (euler (order u) (f u.1)) (embed x)

/-- A polynomial substitution giving the ordinary values from the Euler ones. -/
theorem ordinaryEvaluation [Fintype J] (m : J → ℕ) (f : J → Series)
    (conv : ∀ j k, Converges (euler k (f j))) (x : K) (hx : InDisc x) :
    ∃ e : MvPolynomial (Initial m) K ≃ₐ[K] MvPolynomial (Initial m) K,
      (aeval (eulerValue (m := m) f x) : MvPolynomial (Initial m) K →ₐ[K] ℂ).comp e.toAlgHom =
        aeval (ordinaryValue (m := m) f x) := by
  let r := Finset.univ.sup m
  have bound (u : Initial m) : order u ≤ r :=
    u.2.isLt.le.trans (Finset.le_sup (f := m) (Finset.mem_univ _))
  obtain ⟨e,z,vals,ev⟩ := mixedEvaluation (m := m) f conv x hx r
  let a (u : Initial m) := (x ^ order u)⁻¹
  let T := stepEquiv (fun _ : Initial m => 0) id a (fun _ => 0)
    (fun u => inv_ne_zero (pow_ne_zero _ hx.1))
  have read (u : Initial m) : ordinaryValue f x u = embed (a u) * z u := by
    apply analyticJet (conv u.1) hx
    unfold derivativeTerm
    have h := (vals u).mul_left (embed (a u))
    simpa only [mixedSeries,term,weighted,LinearMap.coe_mk,AddHom.coe_mk,PowerSeries.coeff_mk,
      mix,min_eq_right (bound u),Nat.sub_eq_zero_of_le (bound u),pow_zero,mul_one,map_mul,mul_assoc,
      a] using h
  refine ⟨T.trans e,?_⟩
  change (aeval (eulerValue (m := m) f x) : MvPolynomial (Initial m) K →ₐ[K] ℂ).comp
    (e.toAlgHom.comp T.toAlgHom) = aeval (ordinaryValue (m := m) f x)
  change (aeval (eulerValue (m := m) f x)).comp e.toAlgHom = aeval z at ev
  rw [← AlgHom.comp_assoc,ev]
  apply stepEvaluation
  intro u
  simpa only [lt_self_iff_false,ite_false,add_zero] using read u

theorem jetIdeals [Fintype J] (m : J → ℕ) (f : J → Series)
    (conv : ∀ j k, Converges (euler k (f j))) (x : K) (hx : InDisc x) :
    ∃ e : MvPolynomial (Initial m) K ≃ₐ[K] MvPolynomial (Initial m) K,
      IntermediateField.adjoin K (Set.range (ordinaryValue (m := m) f x)) =
        IntermediateField.adjoin K (Set.range (eulerValue (m := m) f x)) ∧
      RingHom.ker (aeval (ordinaryValue (m := m) f x)).toRingHom =
        Ideal.comap e.toAlgHom.toRingHom (RingHom.ker (aeval (eulerValue (m := m) f x)).toRingHom) := by
  obtain ⟨e,h⟩ := ordinaryEvaluation m f conv x hx
  exact ⟨e,fieldsOfEquiv e h,idealOfEquiv e h⟩

end I4Base.JetTransport
