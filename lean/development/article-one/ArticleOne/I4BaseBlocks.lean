import ArticleOne.I4BaseAll
noncomputable section
namespace I4Base
open ArticleI ArticleI.Manuscript MvPolynomial Finset
open scoped Classical
variable {S : Alphabet} {I J : Type} [Fintype I] [Fintype J]

theorem isolateBlock (D : J → MvPolynomial S K) (pr : ∀ j, Prime (D j))
    (sep : ∀ i j, D i ∣ D j → i = j)
    (B : J → RowRing S) (num : J → MvPolynomial S K)
    (h : ∀ j, (D j : RowRing S) * B j = (num j : RowRing S))
    (P : MvPolynomial S K) (eq : ∑ j, B j = (P : RowRing S)) (i : J) :
    D i ∣ num i := by
  let E := fun j => ∏ k ∈ univ.erase j, D k
  let A := ∏ k, D k
  have split (j : J) : E j * D j = A := prod_erase_mul _ _ (mem_univ j)
  have clear : ∑ j, E j * num j = A * P := by
    apply MvPolynomial.coe_injective _ _
    let L : MvPolynomial S K →+ RowRing S := ⟨⟨fun Q => (Q : RowRing S),by simp⟩,fun _ _ => MvPolynomial.coe_add _ _⟩
    change L (∑ j, E j * num j) = _
    rw [map_sum,MvPolynomial.coe_mul,← eq,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    change ((E j * num j : MvPolynomial S K) : RowRing S) = _
    rw [MvPolynomial.coe_mul,← split j,MvPolynomial.coe_mul,mul_assoc,h]
  have dvd : D i ∣ ∑ j, E j * num j := by
    rw [clear,← split i,mul_assoc]
    exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  rw [← add_sum_erase _ _ (mem_univ i)] at dvd
  have rest : D i ∣ ∑ j ∈ univ.erase i, E j * num j := by
    apply Finset.dvd_sum
    intro j hj
    exact dvd_mul_of_dvd_left (dvd_prod_of_mem D (mem_erase.mpr
      ⟨(mem_erase.mp hj).1.symm,mem_univ i⟩)) _
  apply ((pr i).dvd_or_dvd ((dvd_add_left rest).mp dvd)).resolve_left
  intro r
  obtain ⟨j,hj,d⟩ := ((pr i).dvd_finsetProd_iff D).mp r
  exact (mem_erase.mp hj).1 (sep i j d).symm

theorem blockSymbols (D : J → MvPolynomial S K) (pr : ∀ j, Prime (D j))
    (sep : ∀ i j, D i ∣ D j → i = j)
    (B : I × J → RowRing S) (M : I × J → MvPolynomial S K)
    (h : ∀ t, (D t.2 : RowRing S) * B t = (M t : RowRing S))
    (li : ∀ j, IndependentSymbols (fun i => B (i,j))) : IndependentSymbols B := by
  intro c P eq t
  let b := fun j => ∑ i, c (i,j) • B (i,j)
  let A := fun j => ∑ i, c (i,j) • M (i,j)
  have hb (j : J) : (D j : RowRing S) * b j = (A j : RowRing S) := by
    let L : MvPolynomial S K →+ RowRing S := ⟨⟨fun Q => (Q : RowRing S),by simp⟩,fun _ _ => MvPolynomial.coe_add _ _⟩
    change _ = L (∑ i, c (i,j) • M (i,j))
    unfold b
    rw [map_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    change _ = ((c (i,j) • M (i,j) : MvPolynomial S K) : RowRing S)
    rw [mul_smul_comm,MvPolynomial.coe_smul]
    exact congrArg (fun x : RowRing S => c (i,j) • x) (h (i,j))
  rw [Fintype.sum_prod_type,Finset.sum_comm] at eq
  obtain ⟨Q,q⟩ := isolateBlock D pr sep b A hb P eq t.2
  have nz : (D t.2 : RowRing S) ≠ 0 := fun e => (pr _).ne_zero
    (MvPolynomial.coe_injective _ _ (by simpa using e))
  have poly : b t.2 = (Q : RowRing S) := by
    apply mul_left_cancel₀ nz
    rw [hb,q,MvPolynomial.coe_mul]
  exact li t.2 (fun i => c (i,t.2)) Q poly t.1

def jetShift (N : S → ℕ) (f : Series) (i : Grid N × Fin m) :=
  shifts N (euler i.2.val f) i.1

def rimJet (N : S → ℕ) (f : Series) (i : Rim N × Fin m) :=
  jetShift N f (i.1.val,i.2)

theorem shiftScale (N : S → ℕ) (f : Series) (i : Grid N × Fin m) :
    euler i.2.val (shifts N f i.1) = ((index S i.1.val : K)^i.2.val) • jetShift N f i :=
  eulerDilate _ _ _

theorem rimIndependent (hs : PrimeSet S) (sn : S.Nonempty) (N : S → ℕ)
    {f : Series} (hf : PascalOn (S := S) univ f) (m : ℕ) :
    LinearIndependent K (cl ∘ (rimJet (m := m) N f)) := by
  let w (j : Fin m) := weights (S := S) univ j.val
  let D (j : Fin m) := den S (w j)
  let a (i : Rim N) := i.val.val
  let M (i : Rim N × Fin m) := monomial (a i.1) (1:K)
  let g := rimJet (m := m) N f
  let B i := profile S 1 (g i)
  have nz (j : Fin m) (p : S) : w j p ≠ 0 := (weight_ne hs _).mpr (mem_univ _)
  obtain ⟨p,hp⟩ := sn
  have wn (j : Fin m) : w j ≠ 0 := fun h => nz j ⟨p,hp⟩ (congrFun h _)
  have pr (j : Fin m) : Prime (D j) := denPrime (wn j)
  have sep (i j : Fin m) (h : D i ∣ D j) : i = j :=
    Fin.ext (weight_eq hs (T := univ) (U := univ) ⟨⟨p,hp⟩,mem_univ _⟩
      (denSeparate (wn i) (wn j) h)).2
  have shift (i : Rim N × Fin m) : g i = applyOp S (M i) (euler i.2.val f) :=
    (opMonomial _ _).symm
  have eq (i : Rim N × Fin m) : applyOp S (D i.2) (g i) = applyOp S (M i) PowerSeries.X := by
    have e := eulerEquation hs hf i.2.val
    rw [shift,← opMul hs _ _ e.1,mul_comm,opMul hs _ _ e.1]
    exact congrArg (applyOp S (M i)) e.2
  have b (i : Rim N × Fin m) : RegularOperator S (B i) ∧ g i = operateRow hs (B i) PowerSeries.X :=
    singleSeed hs (by rw [shift]; exact opNormalized _ (eulerEquation hs hf _).1) (pr _).ne_zero (eq i)
  have r (i : Rim N × Fin m) : (D i.2 : RowRing S) * B i = (M i : RowRing S) := by
    have h := eq i
    rw [(b i).2,operateRow_polynomial_mul,← operateRow_polynomial hs (M i) (by simp)] at h
    ext d
    rw [← impulseOperator_read hs,h,impulseOperator_read]
  have ind := blockSymbols D pr sep B M r (fun j =>
    boundarySymbols (N := N) (nz j) a (fun _ _ e => Subtype.ext (Subtype.ext e))
      (fun i => i.val.property) (fun i => i.property) (fun i => B (i,j)) (fun i => r (i,j)))
  have ge : g = fun i => operateRow hs (B i) PowerSeries.X := funext fun i => (b i).2
  change LinearIndependent K (cl ∘ g)
  rw [ge]
  exact classIndependent hs (fun i => (b i).1) ind
end I4Base
