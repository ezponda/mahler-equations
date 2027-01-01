import ArticleOne.I4ContactoCanonical
open ArticleI Finset Real
open scoped Classical
namespace I4Contacto.Effective
noncomputable section
variable {S : Alphabet} {f : Series} {I : Type}

structure Data (S : Alphabet) (f : Series) where
  L : Labels
  Q : MvPolynomial S K
  unit : MvPolynomial.constantCoeff Q ≠ 0
  N : L → MvPolynomial S K
  eq : applyOp S Q f = expression S L N
  U : L → RowRing S
  row : ∀ i, (Q : RowRing S)*U i = N i

def supported (a : Data S f) (s : ℕ) :=
  ∃ (i : a.L) (b : Expn S), s = index S b ∧ MvPowerSeries.coeff b (a.U i) ≠ 0

def cut (hs : PrimeSet S) (a : Data S f) (H W : ℕ) :=
  expression S a.L (fun i => inversePrefix hs H W (a.U i))

lemma regular (a : Data S f) : IsUnit (a.Q : RowRing S) := by
  rw [MvPowerSeries.isUnit_iff_constantCoeff,← MvPowerSeries.coeff_zero_eq_constantCoeff_apply,
    MvPolynomial.coeff_coe,← MvPolynomial.constantCoeff_eq]
  exact isUnit_iff_ne_zero.mpr a.unit

theorem expansion (hs : PrimeSet S) (a : Data S f) {y : ℕ} (hy : PrimitiveIndex S y) :
    profile S y f = ∑ i, a.U i * profile S y (basisSeed i.val) := by
  apply (regular a).mul_right_inj.mp
  rw [← rowAction hs hy,a.eq,expression,map_sum,mul_sum]
  exact sum_congr rfl fun i _ => by rw [rowAction hs hy,← mul_assoc,a.row]

theorem tail (hs : PrimeSet S) (a : Data S f) (hz : PowerSeries.constantCoeff f = 0)
    (H : ℕ) {W : ℕ} (hw : 0 < W) (n : ℕ)
    (hne : PowerSeries.coeff n (f-cut hs a H W) ≠ 0) :
    0 < n ∧ ∃ t, Smooth S t ∧ supported a t ∧ H ≤ t*W ∧ t ∣ n := by
  have hn : 0 < n := by
    by_contra! h
    rw [show n = 0 by omega,PowerSeries.coeff_zero_eq_constantCoeff_apply,map_sub,hz,cut,
      expression,map_sum,sum_eq_zero (fun i _ => opNormalized _ (basisZero _)),sub_zero] at hne
    exact hne rfl
  obtain ⟨b,y,hy,e⟩ := factorIndex hs hn
  rw [e,← profileCoeff,map_sub,expansion hs a hy,cut,expression,map_sum,← sum_sub_distrib,map_sum] at hne
  obtain ⟨i,_,ne⟩ := exists_ne_zero_of_sum_ne_zero hne
  rw [rowAction hs hy,← sub_mul,MvPowerSeries.coeff_mul] at ne
  obtain ⟨⟨j,k⟩,jk,mul⟩ := exists_ne_zero_of_sum_ne_zero ne
  have key := left_ne_zero_of_mul mul
  change MvPowerSeries.coeff j (a.U i - (inversePrefix hs H W (a.U i) : RowRing S)) ≠ 0 at key
  rw [map_sub,MvPolynomial.coeff_coe,prefixCoefficient hs H hw] at key
  split at key
  · exact (key (sub_self _)).elim
  · rename_i h
    rw [sub_zero] at key
    refine ⟨hn,index S j,⟨j,rfl⟩,⟨i,j,rfl,key⟩,le_of_not_gt h,?_⟩
    have eq : j+k = b := mem_antidiagonal.mp jk
    rw [e,← eq,indexAdd,mul_assoc]
    exact dvd_mul_right _ _

def support {g : I → Series} (a : ∀ i, Data S (g i)) (t : ℕ) := ∃ i, supported (a i) t

def sectionCut (hs : PrimeSet S) {g : I → Series} (a : ∀ i, Data S (g i)) (H M : ℕ) :=
  fun i => cut hs (a i) H (M^(Fintype.card S+2))

def fromSeparation (hs : PrimeSet S) {g : I → Series} (sol : ∀ i, SolutionOn S (g i))
    (a : ∀ i, Data S (g i)) {M H J d : ℕ} {E : List ℤ} (pm : 0 < M)
    (sep : let T := shifted E (multipleSet S H M J (support a)) d
           ∀ i ∈ T, ∀ j ∈ T, i < j → i+M^2 < j) :
    Shifts g (sectionCut hs a H M) E d (J*H) (M^2) := by
  apply shiftsOfSupport _ sep
  intro i n hn nz
  obtain ⟨pos,t,sm,s,l,dv⟩ := tail hs (a i) (sol i).2.1 H (pow_pos pm _) n nz
  exact ⟨pos,hn,t,sm,⟨i,s⟩,l,dv⟩
