import Exact.Local
import Exact.Recurrence

/-! Row coordinates for all positive indices of a normalized solution.
The operator action becomes ordinary power series multiplication. -/
noncomputable section
namespace ArticleI
variable {S : Alphabet}
abbrev RowRing (S : Alphabet) := MvPowerSeries S K

def PrimitiveIndex (S : Alphabet) (y : ℕ) := 0 < y ∧ ∀ p : S, ¬p.val ∣ y

def profile (S : Alphabet) (y : ℕ) : Series →ₗ[K] RowRing S where
  toFun f a := PowerSeries.coeff (index S a * y) f
  map_add' f g := by ext a; simp [MvPowerSeries.coeff_apply];rfl
  map_smul' c f := by ext a; simp [MvPowerSeries.coeff_apply];rfl

theorem profileCoeff (S : Alphabet) (y : ℕ) (f : Series) (a : S →₀ ℕ) :
    MvPowerSeries.coeff a (profile S y f) = PowerSeries.coeff (index S a*y) f := rfl

theorem indexAdd (a b : S →₀ ℕ) : index S (a+b) = index S a * index S b := by
  simp [index,pow_add,Finset.prod_mul_distrib]

theorem profileDivides (hs : PrimeSet S) {y : ℕ} (hy : PrimitiveIndex S y)
    (a b : S →₀ ℕ) : index S a ∣ index S b*y ↔ a ≤ b := by
  constructor
  · intro h p
    have le := (Nat.factorization_le_iff_dvd (indexPos hs a).ne'
      (Nat.mul_pos (indexPos hs b) hy.1).ne').mpr h p.val
    rw [Nat.factorization_mul (indexPos hs b).ne' hy.1.ne',Finsupp.add_apply,indexFactor hs,
      indexFactor hs,Nat.factorization_eq_zero_of_not_dvd (hy.2 p),add_zero] at le
    exact le
  · intro he
    exact ⟨index S (b-a)*y,by rw [← mul_assoc,← indexAdd,add_tsub_cancel_of_le he]⟩

theorem rowAction (hs : PrimeSet S) {y : ℕ} (hy : PrimitiveIndex S y)
    (P : MvPolynomial S K) (f : Series) :
    profile S y (applyOp S P f) = (P : RowRing S) * profile S y f := by
  classical
  apply MvPowerSeries.ext; intro b
  conv_rhs => rw [P.as_sum]
  change _ = MvPowerSeries.coeff b (MvPolynomial.coeToMvPowerSeries.ringHom
    (∑ a ∈ P.support, MvPolynomial.monomial a (P.coeff a)) * profile S y f)
  rw [applyOp,map_sum,map_sum,map_sum,Finset.sum_mul,map_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [profileCoeff,PowerSeries.coeff_smul,V,PowerSeries.coeff_mk,
    show ∀ v c, (MvPolynomial.coeToMvPowerSeries.ringHom (MvPolynomial.monomial v c) : RowRing S) = MvPowerSeries.monomial v c from MvPolynomial.coe_monomial,MvPowerSeries.coeff_monomial_mul,profileCoeff]
  simp only [profileDivides hs hy]
  by_cases h : a ≤ b
  · rw [if_pos h,if_pos h]
    have e : index S b*y/index S a = index S (b-a)*y := by
      apply Nat.div_eq_of_eq_mul_left (indexPos hs a)
      rw [mul_comm _ (index S a),← mul_assoc,← indexAdd,add_tsub_cancel_of_le h]
    rw [e,smul_eq_mul]
  · rw [if_neg h,if_neg h,smul_zero]

theorem factorIndex (hs : PrimeSet S) {n : ℕ} (hn : 0 < n) :
    ∃ (a : S →₀ ℕ) (y : ℕ), PrimitiveIndex S y ∧ n = index S a*y := by
  classical
  let a := Finsupp.equivFunOnFinite.symm (fun p : S => n.factorization p.val)
  have dvd : index S a ∣ n := by
    apply (Nat.factorization_le_iff_dvd (indexPos hs a).ne' hn.ne').mp
    intro p
    by_cases h : p ∈ S
    · change (index S a).factorization (⟨p,h⟩ : S).val ≤ _
      rw [indexFactor hs]
      simp [a]
    · unfold index
      rw [Nat.factorization_prod_apply (g := fun q : S => q.val ^ a q) (fun q _ => pow_ne_zero _ (hs q q.property).ne_zero)]
      have eq (q : S) : p ≠ q.val := fun e => h (e.symm ▸ q.property)
      simp [Nat.factorization_pow,fun q : S => (hs q.val q.property).factorization,
        Finsupp.single_eq_of_ne,eq]
  obtain ⟨y,e⟩ := dvd
  have pos : 0 < y := Nat.pos_of_ne_zero (by intro z;rw [z,mul_zero] at e;omega)
  refine ⟨a,y,⟨pos,?_⟩,e⟩
  intro p h
  have k := congrArg (fun m : ℕ => m.factorization p.val) e
  rw [Nat.factorization_mul (indexPos hs a).ne' pos.ne',Finsupp.add_apply,indexFactor hs] at k
  have u := (Nat.factorization_le_iff_dvd (hs _ p.property).ne_zero pos.ne').mpr h p.val
  rw [(hs _ p.property).factorization,Finsupp.single_eq_same] at u
  have he : a p = n.factorization p.val := by simp [a]
  rw [he] at k
  omega

theorem profileExt (hs : PrimeSet S) {f g : Series}
    (h0 : PowerSeries.constantCoeff f = PowerSeries.constantCoeff g)
    (h : ∀ y, PrimitiveIndex S y → profile S y f = profile S y g) : f = g := by
  apply PowerSeries.ext; intro n
  by_cases z : n = 0
  · simpa only [z,PowerSeries.coeff_zero_eq_constantCoeff_apply] using h0
  obtain ⟨a,y,hy,e⟩ := factorIndex hs (Nat.pos_of_ne_zero z)
  rw [e,← profileCoeff,← profileCoeff,h y hy]

theorem factorUnique (hs : PrimeSet S) {a b : S →₀ ℕ} {y z : ℕ}
    (hy : PrimitiveIndex S y) (hz : PrimitiveIndex S z)
    (e : index S a*y = index S b*z) : a = b ∧ y = z := by
  have ab := (profileDivides hs hz a b).mp (by rw [← e];exact dvd_mul_right _ _)
  have ba := (profileDivides hs hy b a).mp (by rw [e];exact dvd_mul_right _ _)
  have h := le_antisymm ab ba
  subst b
  exact ⟨rfl,Nat.eq_of_mul_eq_mul_left (indexPos hs a) e⟩

abbrev Indices (S : Alphabet) := {y : ℕ // PrimitiveIndex S y}

theorem synthesize (hs : PrimeSet S) (F : Indices S → RowRing S) :
    ∃ f : Series, PowerSeries.constantCoeff f = 0 ∧
      ∀ y : Indices S, profile S y f = F y := by
  have existsPair (n : ℕ) (hn : 0 < n) :
      ∃ (a : S →₀ ℕ) (y : Indices S), n = index S a*y.val := by
    obtain ⟨a,y,hy,e⟩ := factorIndex hs hn
    exact ⟨a,⟨y,hy⟩,e⟩
  choose a y eq using existsPair
  let c (n : ℕ) := if hn : 0 < n then MvPowerSeries.coeff (a n hn) (F (y n hn)) else 0
  refine ⟨PowerSeries.mk c,?_,?_⟩
  · rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply,PowerSeries.coeff_mk]
    simp [c]
  · intro z
    apply MvPowerSeries.ext
    intro b
    rw [profileCoeff,PowerSeries.coeff_mk]
    have hn := Nat.mul_pos (indexPos hs b) z.property.1
    have e := factorUnique hs z.property (y _ hn).property (eq _ hn)
    have ey : z = y _ hn := Subtype.ext e.2
    exact (dif_pos hn).trans (by rw [← e.1,← ey])

theorem profileCriterion (hs : PrimeSet S) (P : MvPolynomial S K) (R : Series)
    (hz : PowerSeries.constantCoeff R = 0) :
    (∃ f : Series, PowerSeries.constantCoeff f = 0 ∧ applyOp S P f = R) ↔
      ∀ y : Indices S, (P : RowRing S) ∣ profile S y R := by
  constructor
  · rintro ⟨f,_,rfl⟩ y
    exact ⟨_,rowAction hs y.property P f⟩
  · intro h
    choose F hf using h
    obtain ⟨f,h0,e⟩ := synthesize hs F
    refine ⟨f,h0,profileExt hs ?_ ?_⟩
    · rw [hz,← PowerSeries.coeff_zero_eq_constantCoeff_apply,applyOp,map_sum]
      apply Finset.sum_eq_zero
      intro i _
      simp [V,PowerSeries.coeff_zero_eq_constantCoeff_apply,h0]
    · intro y hy
      rw [rowAction hs hy,e ⟨y,hy⟩]
      exact (hf ⟨y,hy⟩).symm
end ArticleI
