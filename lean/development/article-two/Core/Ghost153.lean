import Core.Return151
noncomputable section
namespace II153
open II105 II150 II151 MvPolynomial
open scoped Classical
attribute [local instance] II118.psZero
variable {l : ℕ} [hp : Fact l.Prime]
    {K L : Type} [Field K] [CharZero K] [NormedField L] [NormedAlgebra ℚ_[l] L]
    {I : Type} {G : I → Type} {j : K →+* L}
variable {R T : Type} [CommRing R] [CommRing T] (s : Columns l j G)

theorem ghostTrunc (a b : WittVector l R) {n : ℕ} (h : WittVector.truncate n a = WittVector.truncate n b)
    (i : Fin n) : WittVector.ghostComponent i.val a = WittVector.ghostComponent i.val b := by
  have E (k : ℕ) (hk : k < n) : a.coeff k = b.coeff k :=
    congrArg (TruncatedWittVector.coeff ⟨k,hk⟩) h
  rw [II118.formula,II118.formula,E _ i.isLt]
  unfold II118.lowerSum
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  rw [E k ((Finset.mem_range.mp hk).trans i.isLt)]

theorem ghostMap (f : R →+* T) (z : WittVector l R) (n : ℕ) :
    WittVector.ghostComponent n (WittVector.map f z) = f (WittVector.ghostComponent n z) := by
  simp only [II118.formula,II118.lowerSum,map_add,map_sum,map_mul,map_pow,map_natCast,WittVector.map_coeff]

omit [CharZero K] in
theorem genericGhost (f : TestPoly K s.dim →+* R) (z : Fin s.count → WittVector l R)
    (h : ∀ i, f (X (some i)) = coords s z i) (i : Fin s.dim) :
    f (ghostVar s i) = WittVector.ghostComponent (s.index i).2.val (z (s.index i).1) := by
  have e : f ∘ (fun k => (X (some k) : TestPoly K s.dim)) = coords s z := funext h
  unfold ghostVar
  simp only [← ghostMap,vecMap,e]
  exact ghostTrunc _ _ (truncCoords s z _) (s.index i).2

theorem ontoGhost (y : Fin s.dim → K) (x : K) :
    ∃ a : Option (Fin s.dim) → K, a none = x ∧ ∀ i, eval a (ghostVar s i) = y i := by
  let : Invertible (l:K) := invertibleOfNonzero (Nat.cast_ne_zero.mpr hp.out.ne_zero)
  let d (i : Fin s.count) (n : ℕ) := if h : n < s.len i then y (s.index.symm ⟨i,⟨n,h⟩⟩) else 0
  let z (i : Fin s.count) := (WittVector.ghostEquiv l K).symm (d i)
  let a := fun k : Option (Fin s.dim) => k.elim x (coords s z)
  refine ⟨a,rfl,fun i => ?_⟩
  rw [genericGhost s (eval a) z (fun k => eval_X (some k))]
  have g : WittVector.ghostComponent (s.index i).2.val (z (s.index i).1) =
      d (s.index i).1 (s.index i).2.val :=
    congrFun ((WittVector.ghostEquiv l K).apply_symm_apply (d (s.index i).1)) _
  rw [g]
  simp [d,(s.index i).2.isLt]
variable {m : ℕ} (A : Matrix (Fin m) (Fin s.dim) K)
theorem faithful (h : Function.Surjective A.mulVec) : Function.Injective (ghostPull s A) := by
  intro P Q e
  apply MvPolynomial.funext
  intro x
  obtain ⟨y,hy⟩ := h (fun k => x (some k))
  obtain ⟨a,ha,ga⟩ := ontoGhost s y (x none)
  have f (P : TestPoly K m) : eval a (ghostPull s A P) = eval x P := by
    change aeval a (ghostPull s A P) = aeval x P
    rw [ghostPull,aeval_bind₁]
    have eq : (fun i : Option (Fin m) => aeval a
        (i.elim (X none) (fun k => ∑ i, C (A k i) * ghostVar s i))) = x := by
      funext i
      cases i with
      | none => exact (eval_X _).trans ha
      | some k =>
        change eval a (∑ i, C (A k i) * ghostVar s i) = _
        simp only [map_sum,map_mul,eval_C,ga]
        exact congrFun hy k
    rw [eq]
  rw [← f,← f Q,e]

def seriesVector (i : Fin s.count) :=
  WittVector.map (PowerSeries.map (II119.base l j).subtype)
    (II118.lift l (II118.expandRing _ l hp.out.ne_zero)
      (II118.seriesLift l (II119.residue l j) (fun u => (II119.ker l j u).mp)
        ZMod.pow_card) (argument s i))

theorem evalGhost (i : Fin s.dim) :
    germ (integralY s) (ghostVar s i) =
      PowerSeries.expand (l^(s.index i).2.val) (pow_ne_zero _ hp.out.ne_zero)
        (PowerSeries.map (II119.base l j).subtype (argument s (s.index i).1)) := by
  let f : TestPoly K s.dim →+* PowerSeries K :=
    (aeval (R := K) (fun u => u.elim PowerSeries.X (integralY s))).toRingHom
  have E (k : Fin s.dim) : f (X (some k)) = coords s (seriesVector s) k := by
    simp [f,coords,seriesVector,integralY,lifted,WittVector.map_coeff]
  change f (ghostVar s i) = _
  rw [genericGhost s f _ E]
  unfold seriesVector
  rw [ghostMap,II119.actualGhost,PowerSeries.map_expand]

theorem agrees (Z : Fin m → PowerSeries K)
    (e : ∀ k, Z k = ∑ i, PowerSeries.C (A k i) *
      PowerSeries.expand (l^(s.index i).2.val) (pow_ne_zero _ hp.out.ne_zero)
        (PowerSeries.map (II119.base l j).subtype (argument s (s.index i).1))) :
    ∀ P, germ (integralY s) (ghostPull s A P) = germ Z P := by
  intro P
  unfold germ ghostPull
  rw [aeval_bind₁]
  congr 2
  funext k
  cases k with
  | none => exact aeval_X _ _
  | some k =>
    have E := evalGhost s
    unfold germ at E
    simp only [Option.elim_some,map_sum,map_mul,aeval_C,E]
    exact (e k).symm
end II153
