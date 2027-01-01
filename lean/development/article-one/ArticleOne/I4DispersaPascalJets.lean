import ArticleOne.I4DispersaPascal

noncomputable section
namespace I4Dispersa
open ArticleI ArticleI.Manuscript I4Base Finset MvPolynomial
open scoped Classical

variable {S : Alphabet} {I : Type} [Fintype I] {m : ℕ}

def pascalJetSymbol (f : Series) (j : ℕ) : RowRing S :=
  profile S 1 (euler j f)

/-- The Euler jet of the sparse Pascal series has numerator one over its weighted linear
denominator. The equality holds in the actual power-series ring used by the arithmetic proof. -/
theorem pascalJetSymbol_spec (hs : PrimeSet S) {T : Finset S} (nonempty : T.Nonempty)
    {f : Series} (hf : PascalOn T f) (j : ℕ) :
    RegularOperator S (pascalJetSymbol (S := S) f j) ∧
    euler j f = operateRow hs (pascalJetSymbol (S := S) f j) PowerSeries.X ∧
    (den S (weights T j) : RowRing S) * pascalJetSymbol (S := S) f j = 1 := by
  obtain ⟨p,hp⟩ := nonempty
  have nz : weights T j ≠ 0 :=
    fun h => (weight_ne hs j).mpr hp (congrFun h p)
  obtain ⟨zero,eq⟩ := eulerEquation hs hf j
  obtain ⟨regular,g⟩ := singleSeed hs zero (denPrime (S := S) nz).ne_zero
    (eq.trans (opOne _).symm)
  refine ⟨regular,g,?_⟩
  have read : applyOp S (den S (weights T j)) (euler j f) = PowerSeries.X := eq
  rw [g,operateRow_polynomial_mul] at read
  unfold pascalJetSymbol
  ext a
  rw [← impulseOperator_read hs,read,← impulseOperator_read hs]
  have o := operateRow_polynomial hs 1 (f := PowerSeries.X) (by simp)
  simpa [opOne] using congrArg (PowerSeries.coeff (index S a)) o.symm

/-- Distinct pairs of prime sets and Euler orders select independent symbols modulo polynomials. -/
theorem pascalJetSymbolsIndependent (hs : PrimeSet S)
    (T : I → Finset S) (ne : ∀ i, (T i).Nonempty) (j : I → ℕ)
    (inj : Function.Injective fun i => (T i,j i))
    (f : I → Series) (hf : ∀ i, PascalOn (T i) (f i)) :
    IndependentSymbols (fun i => pascalJetSymbol (S := S) (f i) (j i)) := by
  let w := fun i => weights (T i) (j i)
  have nz (i : I) : w i ≠ 0 := by
    obtain ⟨p,hp⟩ := ne i
    exact fun h => (weight_ne hs (j i)).mpr hp (congrFun h p)
  have wi : Function.Injective w := by
    intro i k h
    obtain ⟨a,d⟩ := I4Base.weight_eq hs (ne i) (show weights (T i) (j i) = weights (T k) (j k) from h)
    exact inj (Prod.ext a d)
  exact inverses nz wi _ (fun i => (pascalJetSymbol_spec hs (ne i) (hf i) (j i)).2.2)

theorem jointEulerValuesOfLogs (hs : PrimeSet S) (logs : LogInput S)
    (T : I → Finset S) (ne : ∀ i, (T i).Nonempty) (j : I → ℕ)
    (inj : Function.Injective fun i => (T i,j i))
    (f : I → Series) (hf : ∀ i, PascalOn (T i) (f i))
    (x : K) (hx : InDisc x) (y : I → ℂ) (v : Values (fun i => euler (j i) (f i)) x y) :
    AlgebraicIndependent K y := by
  let B i := pascalJetSymbol (S := S) (f i) (j i)
  have spec (i : I) := pascalJetSymbol_spec hs (ne i) (hf i) (j i)
  apply symbolValuesOfLogs hs logs x hx B (fun i => (spec i).1)
    (pascalJetSymbolsIndependent hs T ne j inj f hf) y
  intro i
  change HasSum (term (operateRow hs (B i) PowerSeries.X) (embed x)) (y i)
  rw [← (spec i).2.1]
  exact v i

set_option maxHeartbeats 1300000 in
private theorem mixedOfLogs (hs : PrimeSet S) (logs : LogInput S)
    (T : I → Finset S) (ne : ∀ i, (T i).Nonempty) (inj : Function.Injective T)
    (f : I → Series) (hf : ∀ i, PascalOn (T i) (f i))
    (x : K) (hx : InDisc x) (r : ℕ) :
    ∃ y : I × Fin m → ℂ, (∀ i, HasSum (sample r f x i) (y i)) ∧ AlgebraicIndependent K y := by
  induction r with
  | zero =>
    let g (i : I × Fin m) := euler i.2.val (f i.1)
    have sol (i : I × Fin m) : NormalizedPure S (g i) := by
      have e := eulerEquation hs (hf i.1) i.2.val
      exact ⟨e.1,den S (weights (T i.1) i.2.val),1,by rw [← MvPolynomial.constantCoeff_eq,I4Base.origin]; exact one_ne_zero,
        e.2.trans (opOne _).symm⟩
    obtain ⟨_,y,v,_⟩ := normalizedValuesOfLogs hs logs x hx g sol
    refine ⟨y,?_,jointEulerValuesOfLogs (I := I × Fin m) hs logs (fun i => T i.1) (fun i => ne i.1) (fun i => i.2.val)
      (fun i k e => Prod.ext (inj (congrArg Prod.fst e)) (Fin.ext (congrArg Prod.snd e)))
      (fun i => f i.1) (fun i => hf i.1) x hx y v⟩
    intro i
    have e : sample 0 f x i = term (g i) (embed x) := by
      funext n
      simp [sample,mix,I4Base.falling,term,g,coeffEuler,eulerLet,mul_assoc]
    rw [e]
    exact v i
  | succ r ih =>
    obtain ⟨y,v,ai⟩ := ih
    let z (i : I × Fin m) := y i + if r < i.2.val then embed (-(r:K)) * y (predJet i) else 0
    refine ⟨z,?_,?_⟩
    · intro i
      by_cases h : r < i.2.val
      · have a := (v i).add ((v (predJet i)).mul_left (embed (-(r:K))))
        unfold z
        rw [ite_eq_left h]
        convert a using 1
        funext n
        simp only [sample,step r _ n h,map_add,map_mul,predJet,add_mul,mul_assoc]
      · have e : sample (r+1) f x i = sample r f x i := by
          funext n
          simp [sample,mix,min_eq_right (by omega : i.2.val ≤ r+1),min_eq_right (le_of_not_gt h),
            Nat.sub_eq_zero_of_le (le_of_not_gt h),Nat.sub_eq_zero_of_le (by omega : i.2.val ≤ r+1)]
        simpa [e,z,h] using v i
    · apply triangular (fun i => i.2.val) predJet (fun _ => 1)
        (fun i => if r < i.2.val then -(r:K) else 0) (fun _ => one_ne_zero) ai
      intro i
      by_cases h : r < i.2.val
      · simp [z,predJet,h,show i.2.val-1 < i.2.val by omega]
      · simp [z,h]

theorem jointPureDerivOfLogs (hs : PrimeSet S) (logs : LogInput S)
    (T : I → Finset S) (ne : ∀ i, (T i).Nonempty) (inj : Function.Injective T)
    (f : I → Series) (hf : ∀ i, PascalOn (T i) (f i))
    (x : K) (hx : InDisc x) (m : ℕ) :
    AlgebraicIndependent K (fun i : I × Fin m =>
      iteratedDeriv i.2.val (germ (f i.1)) (embed x)) := by
  obtain ⟨y,v,ai⟩ := mixedOfLogs (m := m) hs logs T ne inj f hf x hx m
  let a (i : I × Fin m) := (x ^ i.2.val)⁻¹
  let z (i : I × Fin m) := embed (a i) * y i
  have nv (i : I × Fin m) : HasSum (derivativeTerm i.2.val (f i.1) x) (z i) := by
    unfold derivativeTerm z
    simpa [sample,derivativeTerm,mix,min_eq_right i.2.isLt.le,
      Nat.sub_eq_zero_of_le i.2.isLt.le,a] using (v i).mul_left (embed (a i))
  have az : AlgebraicIndependent K z :=
    scaleIndependent a (fun i => inv_ne_zero (pow_ne_zero _ hx.1)) (fun _ => rfl) ai
  have conv (i : I) (k : ℕ) : Converges (euler k (f i)) := by
    have e := eulerEquation hs (hf i) k
    apply converges (S := S)
    apply I4Base.solution
    apply purePolynomial hs
    exact ⟨e.1,den S (weights (T i) k),1,by rw [← MvPolynomial.constantCoeff_eq,I4Base.origin]; exact one_ne_zero,
      e.2.trans (opOne _).symm⟩
  have eq : (fun i : I × Fin m => iteratedDeriv i.2.val (germ (f i.1)) (embed x)) = z :=
    funext fun i => analyticJet (conv i.1) hx (nv i)
  rw [eq]
  exact az

end I4Dispersa
