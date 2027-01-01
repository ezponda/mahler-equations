import Exact.Reduction

/-! Truncate the formal inverse by dilation size. The complete rational
right side is retained at each selected dilation. -/
noncomputable section
namespace ArticleI
open MvPolynomial
open scoped Classical
variable {S : Alphabet}

def Smooth (S : Alphabet) (t : ℕ) := ∃ a : S →₀ ℕ, t = index S a

def inversePrefix (hs : PrimeSet S) (H W : ℕ) (U : RowRing S) : MvPolynomial S K :=
  ∑ a ∈ ((Set.finite_Iio H).preimage (indexInj hs).injOn).toFinset,
    if index S a * W < H then monomial a (MvPowerSeries.coeff a U) else 0

theorem prefixCoefficient (hs : PrimeSet S) (H : ℕ) {W : ℕ} (hw : 0 < W)
    (U : RowRing S) (a : S →₀ ℕ) :
    (inversePrefix hs H W U).coeff a =
      if index S a * W < H then MvPowerSeries.coeff a U else 0 := by
  rw [inversePrefix,coeff_sum,Finset.sum_eq_single a]
  · split <;> simp
  · intro b _ ne
    split <;> simp [coeff_monomial,ne]
  · intro ha
    rw [Set.Finite.mem_toFinset,Set.mem_preimage,Set.mem_Iio] at ha
    have le := Nat.le_mul_of_pos_right (index S a) hw
    simp [show ¬ index S a * W < H by omega]

theorem allowedOp (hs : PrimeSet S) (P : MvPolynomial S K)
    {R : Series} (hr : AllowedRHS R) : AllowedRHS (applyOp S P R) := by
  apply seedSpaceAllowed
  apply Submodule.sum_mem
  intro i _
  exact seedSpace.smul_mem _ (dilateMem (indexPos hs i) (rationalSeedSpace hr))

theorem prefixTail (hs : PrimeSet S) {f : Series} (hz : PowerSeries.constantCoeff f = 0)
    (Q : MvPolynomial S K) (U : RowRing S) (u : U * (Q : RowRing S) = 1)
    (H : ℕ) {W : ℕ} (hw : 0 < W) (n : ℕ)
    (hne : PowerSeries.coeff n (f - applyOp S (inversePrefix hs H W U) (applyOp S Q f)) ≠ 0) :
    0 < n ∧ ∃ t, Smooth S t ∧ H ≤ t*W ∧ t ∣ n := by
  have hn : 0 < n := by
    by_contra! h
    rw [show n = 0 by omega,PowerSeries.coeff_zero_eq_constantCoeff_apply,map_sub,hz,
      opNormalized _ (opNormalized _ hz),sub_zero] at hne
    exact hne rfl
  obtain ⟨a,y,hy,e⟩ := factorIndex hs hn
  rw [e,← profileCoeff,map_sub,rowAction hs hy] at hne
  let R := applyOp S Q f
  have recEq : profile S y f = U * profile S y R := by
    rw [show R = _ from rfl,rowAction hs hy,← mul_assoc,u,one_mul]
  change MvPowerSeries.coeff a
    (profile S y f - (inversePrefix hs H W U : RowRing S) * profile S y R) ≠ 0 at hne
  rw [recEq,← sub_mul,MvPowerSeries.coeff_mul] at hne
  obtain ⟨⟨b,c⟩,bc,ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  have key := left_ne_zero_of_mul ne
  change MvPowerSeries.coeff b (U - (inversePrefix hs H W U : RowRing S)) ≠ 0 at key
  rw [map_sub,coeff_coe,prefixCoefficient hs H hw] at key
  refine ⟨hn,index S b,⟨b,rfl⟩,?_,?_⟩
  · by_contra! lt
    rw [if_pos lt,sub_self] at key
    exact key rfl
  · have eq : b+c = a := Finset.mem_antidiagonal.mp bc
    rw [e,← eq,indexAdd,mul_assoc]
    exact dvd_mul_right _ _

structure PrefixData (S : Alphabet) (f : Series) where
  Q : MvPolynomial S K
  unit : constantCoeff Q ≠ 0
  U : RowRing S
  inv : U * (Q : RowRing S) = 1
  rhs : AllowedRHS (applyOp S Q f)

theorem preparePrefix {f : Series} (hf : SolutionOn S f) : Nonempty (PrefixData S f) := by
  obtain ⟨hs,hz,P,hp,hr⟩ := hf
  obtain ⟨Q,_,u,g⟩ := normalizedOperator hs hp hz hr
  have hu : IsUnit (Q : RowRing S) := by
    rw [MvPowerSeries.isUnit_iff_constantCoeff,← MvPowerSeries.coeff_zero_eq_constantCoeff_apply,
      coeff_coe,← constantCoeff_eq]
    exact isUnit_iff_ne_zero.mpr u
  obtain ⟨U,inv⟩ := hu.exists_right_inv
  exact ⟨⟨Q,u,U,(mul_comm _ _).trans inv,g⟩⟩

def prefixAt {f : Series} (hs : PrimeSet S) (a : PrefixData S f) (H W : ℕ) :=
  applyOp S (inversePrefix hs H W a.U) (applyOp S a.Q f)

theorem prefixValue {f : Series} (hs : PrimeSet S) (a : PrefixData S f) (H W : ℕ)
    {α : K} (ha : InDisc α) :
    ∃ k : K, HasSum (term (prefixAt hs a H W) (embed α)) (embed k) := by
  have h : AllowedRHS (prefixAt hs a H W) := allowedOp hs _ a.rhs
  have sum := (rhsConverges h _ ha.2).of_norm.hasSum
  obtain ⟨_,N,D,r,_⟩ := h
  obtain ⟨k,g⟩ := regularAt (show prefixAt hs a H W ∈ rational from ⟨N,D,r⟩) sum
  exact ⟨k,(regularSum g sum) ▸ sum⟩

theorem smoothPair {p q : ℕ} (ne : p ≠ q) {t : ℕ} (h : Smooth {p,q} t) :
    ∃ i j : ℕ, t = p^i*q^j := by
  obtain ⟨a,rfl⟩ := h
  let b (n : ℕ) := if hn : n ∈ ({p,q} : Alphabet) then a ⟨n,hn⟩ else 0
  refine ⟨b p,b q,?_⟩
  have e := Finset.prod_subtype ({p,q} : Alphabet) (p:=fun n => n ∈ ({p,q} : Alphabet)) (F:=inferInstanceAs (Fintype ↥({p,q} : Alphabet)))
    (fun _ => Iff.rfl) (fun n => n ^ b n)
  rw [Finset.prod_pair ne] at e
  rw [e,index]
  apply Finset.prod_congr rfl
  intro i _
  simp only [b,dif_pos i.property]
end ArticleI
