import Exact.Expansion

/-! Composition, enlargement and retraction for polynomial operators. -/
noncomputable section
namespace ArticleI
open MvPolynomial
variable {S T : Alphabet}

theorem opZero (f : Series) : applyOp S 0 f = 0 := by simp [applyOp]

theorem opAdd (P Q : MvPolynomial S K) (f : Series) :
    applyOp S (P+Q) f = applyOp S P f + applyOp S Q f := by
  have e := opSub (P+Q) Q f
  rw [add_sub_cancel_right] at e
  exact (sub_eq_iff_eq_add.mp e.symm)

theorem opC (a : K) (f : Series) : applyOp S (C a) f = a • f := by
  by_cases ha : a = 0
  · simp [ha,opZero]
  change applyOp S (monomial 0 a) f = _
  simp [applyOp,ha,index,Vone]

theorem opNormalized (P : MvPolynomial S K) {f : Series} (hz : PowerSeries.constantCoeff f = 0) :
    PowerSeries.constantCoeff (applyOp S P f) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply,applyOp,map_sum]
  apply Finset.sum_eq_zero
  intro i _
  simp [V,PowerSeries.coeff_zero_eq_constantCoeff_apply,hz]

theorem opMul (hs : PrimeSet S) (P Q : MvPolynomial S K) {f : Series}
    (hz : PowerSeries.constantCoeff f = 0) :
    applyOp S (P*Q) f = applyOp S P (applyOp S Q f) := by
  apply profileExt hs
  · rw [opNormalized _ hz,opNormalized _ (opNormalized _ hz)]
  intro y hy
  rw [rowAction hs hy,rowAction hs hy,rowAction hs hy,coe_mul,mul_assoc]

theorem opLinear (hs : PrimeSet S) (P : MvPolynomial S K) :
    ∃ L : Series →ₗ[K] Series, ∀ f, L f = applyOp S P f := by
  let L : Series →ₗ[K] Series := ∑ a ∈ P.support,
    P.coeff a • (PowerSeries.expand (index S a) (indexPos hs a).ne').toLinearMap
  exact ⟨L,fun f => by simp [L,applyOp,LinearMap.sum_apply,fun a => Vexpand (indexPos hs a).ne']⟩

def includePrime (h : S ⊆ T) : S → T := fun p => ⟨p.val,h p.property⟩

def widen (h : S ⊆ T) := rename (R:=K) (includePrime h)

def restrictOp (S T : Alphabet) : MvPolynomial T K →ₐ[K] MvPolynomial S K :=
  aeval (fun p : T => if h : p.val ∈ S then X (⟨p.val,h⟩ : S) else 0)

theorem retractOp (h : S ⊆ T) (P : MvPolynomial S K) :
    restrictOp S T (widen h P) = P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [widen,restrictOp]
  | add P Q hp hq => rw [map_add,map_add,hp,hq]
  | mul_X P p hp =>
    rw [map_mul,map_mul,hp]
    simp [widen,restrictOp,includePrime]

theorem widenNe (h : S ⊆ T) {P : MvPolynomial S K} (hp : P ≠ 0) : widen h P ≠ 0 := by
  intro e
  have eq := retractOp h P
  rw [e,map_zero] at eq
  exact hp eq.symm

theorem widenDvd (h : S ⊆ T) (P Q : MvPolynomial S K) :
    widen h P ∣ widen h Q ↔ P ∣ Q := by
  constructor
  · intro e
    simpa only [retractOp] using map_dvd (restrictOp S T) e
  · exact map_dvd _

theorem widenAction (hs : PrimeSet S) (ht : PrimeSet T) (h : S ⊆ T)
    (P : MvPolynomial S K) {f : Series} (hz : PowerSeries.constantCoeff f = 0) :
    applyOp T (widen h P) f = applyOp S P f := by
  induction P using MvPolynomial.induction_on with
  | C a => rw [widen,rename_C,opC,opC]
  | add P Q hp hq => rw [map_add,opAdd,opAdd,hp,hq]
  | mul_X P p hp =>
    rw [mul_comm,map_mul,opMul ht _ _ hz,opMul hs _ _ hz,hp,widen,rename_X,opVar,opVar]
    rfl

theorem indexCovers (hs : PrimeSet S) {d : ℕ} (hd : 0 < d) (sub : d.primeFactors ⊆ S) :
    ∃ a : S →₀ ℕ, index S a = d := by
  obtain ⟨a,y,hy,e⟩ := factorIndex hs hd
  refine ⟨a,?_⟩
  have ey : y = 1 := by
    by_contra hn
    obtain ⟨p,hp,div⟩ := Nat.exists_prime_and_dvd hn
    have pd : p ∣ d := e.symm ▸ dvd_mul_of_dvd_right div _
    exact hy.2 ⟨p,sub (Nat.mem_primeFactors.mpr ⟨hp,pd,hd.ne'⟩)⟩ div
  rw [ey,mul_one] at e
  exact e.symm
end ArticleI
