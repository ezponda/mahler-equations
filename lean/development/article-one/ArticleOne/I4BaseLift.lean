import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.AlgebraicIndependent.Defs
import Mathlib.Tactic.Ring
noncomputable section
namespace I4Base.Lift
open MvPolynomial
variable {I J K : Type} [CommRing K] [IsDomain K]
def tr (v : I → K) : MvPolynomial I K →ₐ[K] MvPolynomial I K :=
  aeval fun i => X i + C (v i)

theorem cancel (v : I → K) (P : MvPolynomial I K) : tr (-v) (tr v P) = P := by
  have e : (tr (-v)).comp (tr v) = AlgHom.id K _ := by
    ext i
    simp [tr,add_assoc]
  exact DFunLike.congr_fun e P

theorem lower (v : I → K) (P : MvPolynomial I K) (hp : 0 < P.totalDegree) :
    (tr v P - P).totalDegree < P.totalDegree := by
  have m : ∀ s a, let p : MvPolynomial I K := monomial s a;
                   tr v p = p ∨ (tr v p - p).totalDegree < p.totalDegree := by
    apply induction_on_monomial (motive := fun p : MvPolynomial I K =>
      tr v p = p ∨ (tr v p - p).totalDegree < p.totalDegree)
    · intro a; left; simp [tr]
    intro p i h
    by_cases z : p = 0
    · simp [z]
    right
    rw [totalDegree_mul_of_isDomain z (X_ne_zero i),totalDegree_X]
    have b : (tr v p).totalDegree ≤ p.totalDegree := by
      rcases h with e|e
      · exact le_of_eq (congrArg totalDegree e)
      simpa using (totalDegree_add (tr v p - p) p).trans (max_le e.le le_rfl)
    rw [show tr v (p * X i) - p * X i =
        (tr v p - p)*X i + tr v p*C (v i) by
          rw [map_mul,show tr v (X i) = X i + C (v i) by simp [tr]]; ring]
    apply lt_of_le_of_lt (totalDegree_add ..)
    apply max_lt
    · rcases h with e|e
      · simp [e]
      apply lt_of_le_of_lt (totalDegree_mul ..)
      rw [totalDegree_X]; omega
    · apply lt_of_le_of_lt (totalDegree_mul ..)
      rw [totalDegree_C]; omega
  have e : tr v P - P = ∑ s ∈ P.support,
      (tr v (monomial s (P.coeff s)) - monomial s (P.coeff s)) := by
    rw [Finset.sum_sub_distrib,← map_sum,← as_sum]
  rw [e]
  apply Nat.lt_of_le_pred hp
  apply totalDegree_finsetSum_le
  intro s hs
  rcases m s (P.coeff s) with h|h
  · simp [h]
  exact Nat.le_pred_of_lt (h.trans_le ((totalDegree_monomial_le ..).trans (le_totalDegree hs)))

theorem degree (v : I → K) (P : MvPolynomial I K) :
    (tr v P).totalDegree = P.totalDegree := by
  by_cases h : P.totalDegree = 0
  · have e := totalDegree_eq_zero_iff_eq_C.mp h
    conv => lhs; rw [e]
    simp [tr,h]
  simpa using totalDegree_add_eq_right_of_totalDegree_lt (lower v P (Nat.pos_of_ne_zero h))

theorem top (v : I → K) (P : MvPolynomial I K) :
    homogeneousComponent P.totalDegree (tr v P) = homogeneousComponent P.totalDegree P := by
  by_cases h : P.totalDegree = 0
  · have e := totalDegree_eq_zero_iff_eq_C.mp h
    have eq : tr v P = P := by rw [e]; simp [tr]
    rw [eq]
  apply sub_eq_zero.mp
  rw [← map_sub]
  exact homogeneousComponent_eq_zero _ _ (lower v P (Nat.pos_of_ne_zero h))

variable {A R : Type} [CommRing A] [Algebra K A] [CommRing R] [Algebra K R]

theorem substZero (g : J → A) (ind : AlgebraicIndependent K g)
    (F : I → MvPolynomial J K) (P : MvPolynomial I K)
    (h : aeval (fun i => aeval g (F i)) P = 0) (y : J → R) :
    aeval (fun i => aeval y (F i)) P = 0 := by
  have comp {T : Type} [CommRing T] [Algebra K T] (x : J → T) :
      aeval (fun i => aeval x (F i)) = (aeval x).comp (aeval F) := by
    ext i; simp
  rw [comp] at h ⊢
  have e : aeval F P = 0 :=
    (algebraicIndependent_iff_injective_aeval.mp ind) (by rw [map_zero]; exact h)
  simp [e]

theorem specialize (v : I → R) (π : R →ₐ[K] K) (hv : ∀ i, π (v i) = 0)
    (P : MvPolynomial I K) :
    MvPolynomial.map π.toRingHom (aeval (fun i => X i + C (v i)) P) = P := by
  let f : MvPolynomial I K →ₐ[K] MvPolynomial I R := aeval fun i => X i + C (v i)
  have e : (MvPolynomial.map π.toRingHom).comp f.toRingHom = RingHom.id _ := by
    ext x
    · simp [f]
    · simp [f,hv]
  exact DFunLike.congr_fun e P

theorem affine [Fintype J] (g : J → A) (ind : AlgebraicIndependent K g)
    (M : I → J → K) (b : I → K) (P : MvPolynomial I K)
    (h : aeval (fun i => (∑ j, algebraMap K A (M i j) * g j) + algebraMap K A (b i)) P = 0)
    (y : J → R) (r : I → R) :
    eval (fun i => (∑ j, algebraMap K R (M i j) * y j) + r i)
      (aeval (fun i => X i + C (algebraMap K R (b i) - r i)) P) = 0 := by
  let F : I → MvPolynomial J K := fun i => (∑ j, C (M i j) * X j) + C (b i)
  have t := substZero g ind F P (by simpa [F] using h) y
  let f : MvPolynomial I K →ₐ[K] MvPolynomial I R :=
    aeval fun i => X i + C (algebraMap K R (b i) - r i)
  let x := fun i => (∑ j, algebraMap K R (M i j) * y j) + r i
  have e : (eval x).comp f.toRingHom = (aeval (fun i => aeval y (F i))).toRingHom := by
    ext i
    · simp [f]
    · simp [f,x,F]
  exact (DFunLike.congr_fun e P).trans t

theorem lifted [IsDomain R] (inj : Function.Injective (algebraMap K R))
    (v : I → R) (P : MvPolynomial I K) :
    let Q : MvPolynomial I R := aeval (fun i => X i + C (v i)) P
    Q.totalDegree = P.totalDegree ∧
    homogeneousComponent P.totalDegree Q =
      MvPolynomial.map (algebraMap K R) (homogeneousComponent P.totalDegree P) := by
  let f : MvPolynomial I K →ₐ[K] MvPolynomial I R := aeval fun i => X i + C (v i)
  have e : f.toRingHom = (tr v).toRingHom.comp (MvPolynomial.map (algebraMap K R)) := by
    ext i <;> simp [f,tr]
  let T := MvPolynomial.map (algebraMap K R) P
  have d : T.totalDegree = P.totalDegree := by
    unfold T totalDegree
    rw [support_map_of_injective P inj]
  change (f.toRingHom P).totalDegree = _ ∧ homogeneousComponent _ (f.toRingHom P) = _
  rw [e]
  change (tr v T).totalDegree = _ ∧ homogeneousComponent _ (tr v T) = _
  refine ⟨(degree v T).trans d,?_⟩
  have h := top v T
  rw [d] at h
  rw [h]
  ext i
  by_cases z : i.degree = P.totalDegree <;> simp [T,coeff_homogeneousComponent,coeff_map,z]

theorem liftdegree [Fintype J] [IsDomain R] (π : R →ₐ[K] K)
    (g : J → A) (ind : AlgebraicIndependent K g) (M : I → J → K)
    (r : I → R) (P : MvPolynomial I K)
    (h : aeval (fun i => (∑ j, algebraMap K A (M i j) * g j) +
      algebraMap K A (π (r i))) P = 0) :
    let Q : MvPolynomial I R := aeval (fun i => X i + C (algebraMap K R (π (r i)) - r i)) P
    MvPolynomial.map π.toRingHom Q = P ∧ Q.totalDegree = P.totalDegree ∧
    homogeneousComponent P.totalDegree Q =
      MvPolynomial.map (algebraMap K R) (homogeneousComponent P.totalDegree P) ∧
    ∀ y : J → R, eval (fun i => (∑ j, algebraMap K R (M i j) * y j) + r i) Q = 0 := by
  let v := fun i => algebraMap K R (π (r i)) - r i
  have inj : Function.Injective (algebraMap K R) :=
    Function.LeftInverse.injective (g := π) (fun x => π.commutes x)
  obtain ⟨d,t⟩ := lifted inj v P
  exact ⟨specialize v π (fun i => by simp [v]) P,d,t,
    fun y => affine g ind M (fun i => π (r i)) P h y r⟩

theorem liftEval [Fintype J] {T : Type} [CommRing T] [Algebra K T] (ρ : R →ₐ[K] T)
    (g : J → A) (ind : AlgebraicIndependent K g) (M : I → J → K)
    (b : I → K) (r : I → R) (P : MvPolynomial I K)
    (h : aeval (fun i => (∑ j, algebraMap K A (M i j) * g j) +
      algebraMap K A (b i)) P = 0) (y : J → T) :
    eval₂Hom ρ.toRingHom (fun i => (∑ j, algebraMap K T (M i j) * y j) + ρ (r i))
      (aeval (fun i => X i + C (algebraMap K R (b i) - r i)) P) = 0 := by
  let f : MvPolynomial I K →ₐ[K] MvPolynomial I R :=
    aeval fun i => X i + C (algebraMap K R (b i) - r i)
  let u : MvPolynomial I K →ₐ[K] MvPolynomial I T :=
    aeval fun i => X i + C (algebraMap K T (b i) - ρ (r i))
  have e : (MvPolynomial.map ρ.toRingHom).comp f.toRingHom = u.toRingHom := by
    ext i <;> simp [f,u]
  let x := fun i => (∑ j, algebraMap K T (M i j) * y j) + ρ (r i)
  have a : eval x (u P) = 0 := affine g ind M b P h y (fun i => ρ (r i))
  have t : MvPolynomial.map ρ.toRingHom (f P) = u P := DFunLike.congr_fun e P
  rw [← t] at a
  rw [eval_map] at a
  exact a
end I4Base.Lift
