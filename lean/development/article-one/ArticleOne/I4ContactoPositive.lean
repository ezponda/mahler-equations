import ArticleOne.I4ContactoMean
open ArticleI Polynomial
namespace I4Contacto
noncomputable section
variable {ι τ : Type*} [Fintype ι] [Fintype τ] {p n d : ℕ} {g : Rot p}

def flatPoly (A E : ι → K[X]) (k : ℕ) := ∑ i, row k A i * E i
lemma flatCoeff (A E : ι → K[X]) (k j : ℕ) :
    (flatPoly A E k).coeff j = ∑ i, (A i).coeff k * (E i).coeff j := by
  simp [flatPoly,finsetSum_coeff,row,coeff_C_mul]

lemma polyMoved (E : K[X]) (a : Option Label) (e0 : E.coeff 0 = 0) (e : E.coeff d = 0)
    (ξ : Rot p) : rotate ξ (E : Series) ∈ avoids d a := by
  rw [rotatePolynomial]
  apply polyAvoid
  · rw [comp_C_mul_X_coeff,e0,zero_mul]
  · left
    rw [comp_C_mul_X_coeff,e,zero_mul]

def flatRat (A : ι → K[X]) (k : ℕ) (x : ι → τ → Term p) :=
  ∑ i, emb (row k A i) * ∑ t, (x i t).rat
def flatSeries (A : ι → K[X]) (k : ℕ) (x : ι → τ → Term p) :=
  ∑ i, (A i).coeff k • ∑ t, (x i t).ps

lemma flatRep (A : ι → K[X]) (k : ℕ) (x : ι → τ → Term p) :
    Represents (flatRat A k x) (flatSeries A k x) :=
  sumRep _ _ fun i => repScalar _ (sumRep _ _ fun t => (x i t).rep)

lemma flatBound (A : ι → K[X]) (k : ℕ) (x : ι → τ → Term p) :
    (flatRat A k x).intDegree ≤ 0 :=
  denseDegree (row k A) _ 0 (fun i => by simp [row])
    (fun i => degreeSum _ _ fun t => (x i t).bound)

lemma flatIncrement (A E : ι → K[X]) (k : ℕ) (x : ι → τ → Term p) (f : ι → Series)
    (h : ∀ i, increment (f i) g = (E i : Series) + ∑ t, (x i t).ps) :
    increment (∑ i, (A i).coeff k • f i) g =
      (flatPoly A E k : Series) + flatSeries A k x := by
  have t := congrArg (Polynomial.coeToPowerSeries.ringHom (R:=K))
    (show flatPoly A E k = ∑ i, row k A i * E i from rfl)
  rw [map_sum] at t
  change (flatPoly A E k : Series) = _ at t
  rw [t,increment,map_sum,← Finset.sum_sub_distrib,flatSeries,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul,← smul_sub,← increment,h i,smul_add]
  change _ = ((C _ * _ : K[X]) : Series) + _
  simp [PowerSeries.smul_eq_C_mul]

theorem positiveTest (hp : p.Prime) (prim : IsPrimitiveRoot (rootVal p g) (p^n))
    (f : ι → Series) (seed : ∀ i, f i ∈ seedSpace)
    (A E : ι → K[X]) (P : K[X]) (x : ι → τ → Term p)
    (inc : ∀ i, increment (f i) g = (E i : Series) + ∑ t, (x i t).ps)
    (e0 : ∀ i, (E i).coeff 0 = 0)
    {s q D : ℕ} (hs : 0 < s) (J : Finset ℕ) (m : ℕ → ℕ)
    (pr : ∀ j ∈ J, Nat.Prime j) (other : p ∉ J)
    (cop : Nat.Coprime q p) (fac : ∀ j ∈ J, j^(m j) ∣ q)
    (loss : ∀ j ∈ J, s.factorization j < m j)
    (width : D < s) (degree : ∀ i, (A i).natDegree ≤ D) (dp : P.natDegree ≤ D)
    (support : ∀ i t, (∀ j ∈ J, j^(m j) ∣ (x i t).d*(x i t).a.level) → s ∣ (x i t).d)
    (dv : q ∣ d) (low : ¬ p^n ∣ d) (a : Option Label)
    (sep : a = none → 2*D < d ∧ ∃ r, D < r ∧ r ∣ d ∧
      ∀ i j, (E i).coeff j ≠ 0 → d ≤ 2*j → r ∣ j)
    (k : ℕ) {v : K} (hv : v ≠ 0)
    (detected : (∑ i, (A i).coeff k • f i) - v • V d (basisSeed a) ∈ avoids d a) :
    ∑ i, (A i : Series) * increment (f i) g ≠ (P : Series) := by
  intro relation
  simp_rw [inc] at relation
  have clean (b : Kˣ) (hb : q ∣ orderOf b) : Reg (b : K) (flatRat A k x) := by
    have t := positiveRows hp A E P x relation hs b J m pr other
      (fun j hj => (fac j hj).trans hb) loss (fun i => (degree i).trans_lt width) support k
    simp only [mul_add,Finset.sum_add_distrib] at t
    have r := t.sub (regSum _ fun i => (regPoly _ (row k A i)).mul (regPoly _ (E i)))
    rwa [add_sub_cancel_left] at r
  have dz : PowerSeries.constantCoeff (flatSeries A k x) = 0 := by
    simp [flatSeries,map_sum,Term.zero]
  have rz : Reg 0 (flatRat A k x) :=
    regSum _ fun i => (regPoly _ _).mul (regSum _ fun t => (x i t).reg)
  apply forbidden (d := d) a (Nat.pos_of_ne_zero (fun z => low (z ▸ dvd_zero _))) hv detected
  apply meanAvoid hp prim a low _ (Submodule.sum_mem _ fun i _ => seedSpace.smul_mem _ (seed i))
  intro j
  rw [flatIncrement A E k x f inc,map_add]
  apply (avoids d a).add_mem _ (movedAvoid q cop dv a (flatRep A k x) dz rz (flatBound A k x)
    clean (g^j))
  rw [rotatePolynomial]
  apply polyAvoid
  · rw [comp_C_mul_X_coeff,flatCoeff]
    simp [e0]
  by_cases z : a = none
  · left
    obtain ⟨big,r,wide,divs,gap⟩ := sep z
    rw [comp_C_mul_X_coeff,flatCoeff,positiveInfinity A E P x relation degree dp big wide divs gap,
      zero_mul]
  · exact Or.inr z
