import ArticleOne.I4ContactoContact
import Exact.PeriodSupport
open ArticleI PowerSeries Finset
open scoped Classical
namespace I4Contacto
noncomputable section
variable {p n : ℕ} {S : Alphabet} {f : Series}
lemma periodBudget (h : f ∈ seedSpace) :
    ∃ c : ℕ, 0 < c ∧ ∀ (t k r : ℕ), c ∣ t → c ≤ k → 0 < r →
      ∀ d : ℕ, 0 < d → d ∣ r →
      shortZ (t*r*(k+2)) (periodFactor (t*r) k * V d f) ∨ t = 0 := by
  induction h using Submodule.span_induction with
  | mem f h =>
    obtain ⟨s,hs,a,rfl⟩ := h
    cases a with
    | none =>
      refine ⟨s,hs,?_⟩
      intro t k r ht _ hr d hd dr
      by_cases z : t = 0
      · exact Or.inr z
      left
      rw [Vcompose hd.ne' hs.ne']
      apply fitsDegree (Nat.mul_pos hd hs) (Nat.mul_le_mul_left _ (by omega))
      change t*r*(k+1)+d*s ≤ _
      have l := Nat.le_of_dvd (Nat.mul_pos (Nat.pos_of_ne_zero z) hr)
        (show d*s ∣ t*r by rw [mul_comm d]; exact mul_dvd_mul ht dr)
      rw [show k+2=k+1+1 by omega,Nat.mul_succ (t*r) (k+1)]
      omega
    | some a =>
      refine ⟨s*a.level*(a.weight+1),Nat.mul_pos (Nat.mul_pos hs a.positive) (by omega),?_⟩
      intro t k r ht hk hr d hd dr
      left
      rw [Vcompose hd.ne' hs.ne']
      apply fitsDegree (Nat.mul_pos hd hs) (Nat.mul_le_mul_left _ (by omega))
      have l := Nat.le_mul_of_pos_left (a.weight+1) (Nat.mul_pos hs a.positive)
      refine ⟨by omega,?_⟩
      rw [mul_assoc,mul_comm d]
      exact mul_dvd_mul ((dvd_mul_right _ _).trans ht) dr
  | zero =>
    exact ⟨1,one_pos,fun _ _ _ _ _ _ d hd _ =>
      Or.inl ⟨0,by simp,by simp [Vexpand hd.ne']⟩⟩
  | add x y _ _ hx hy =>
    obtain ⟨a,ha,u⟩ := hx
    obtain ⟨b,hb,v⟩ := hy
    refine ⟨a*b,Nat.mul_pos ha hb,?_⟩
    intro t k r ht hk hr d hd dr
    by_cases z : t = 0
    · exact Or.inr z
    left
    rw [Vexpand hd.ne',map_add,← Vexpand,← Vexpand,mul_add (periodFactor _ _)]
    exact shortAdd ((u t k r ((dvd_mul_right _ _).trans ht)
      ((Nat.le_mul_of_pos_right _ hb).trans hk) hr d hd dr).resolve_right z)
      ((v t k r ((dvd_mul_left _ _).trans ht)
      ((Nat.le_mul_of_pos_left _ ha).trans hk) hr d hd dr).resolve_right z)
  | smul a x _ hx =>
    obtain ⟨c,hc,u⟩ := hx
    refine ⟨c,hc,?_⟩
    intro t k r ht hk hr d hd dr
    by_cases z : t = 0
    · exact Or.inr z
    left
    rw [Vexpand hd.ne',map_smul,← Vexpand,mul_smul_comm]
    apply finiteShort
    intro i hi
    rw [map_smul,shortVanish ((u t k r ht hk hr d hd dr).resolve_right z) hi,smul_zero]
lemma periodShift {g : Rot p} {t : ℕ} (e : g^t = 1) (k : ℕ) :
    rotate g (periodFactor t k) = periodFactor t k := by
  have v : (rootVal p g)^t = 1 := by rw [← map_pow,e,map_one]
  change rescale _ _ = _
  rw [periodFactor,map_pow,map_sub,map_one,map_pow,rescale_X,mul_pow,← map_pow,v,map_one,one_mul]

lemma clearSingle (hp : p.Prime) {g : Rot p} (e : g^(p^n) = 1)
    {t k H : ℕ} (h : ∀ d : ℕ, 0 < d → d ∣ p^n →
      shortZ H (periodFactor (t*p^n) k * V d f))
    (P : MvPolynomial (↥({p} : Alphabet)) K) :
    shortZ H (periodFactor (t*p^n) k * increment (applyOp {p} P f) g) := by
  rw [increment,applyOp,map_sum,← sum_sub_distrib,Finset.mul_sum]
  apply shortSum
  intro a _
  rw [singleIndex,map_smul,← smul_sub,mul_smul_comm]
  apply finiteShort
  intro i hi
  rw [map_smul]
  by_cases le : a (singlePrime p) ≤ n
  · have u := h _ (pow_pos hp.pos _) (pow_dvd_pow _ le)
    have v := smallRot g u
    have eq (s w : Series) : rotate g (s*w) = rotate g s * rotate g w :=
      map_mul (rescale (rootVal p g)) _ _
    rw [eq,periodShift (show g^(t*p^n) = 1 by rw [mul_comm,pow_mul,e,one_pow])] at v
    rw [mul_sub,shortVanish (smallSub v u) hi,smul_zero]
  · obtain ⟨j,hj⟩ := pow_dvd_pow p (le_of_not_ge le)
    rw [rotateDilate g (pow_pos hp.pos _),hj,pow_mul,e,one_pow,rotateOne,sub_self,mul_zero,
      map_zero,smul_zero]
variable {ι : Type} [Fintype ι]
theorem oneAxisClear (hp : p.Prime) (u : ι → Series)
    (sol : ∀ i, SolutionOn {p} (u i)) (fix : ∀ i, u i ∈ fixedMod p) :
    linearClearing p u := by
  have hs : PrimeSet {p} := by simpa [PrimeSet]
  obtain ⟨T,L,h,P,A,ht,⟨D,e⟩,eq,_⟩ := sectionFamily hs (singlePrime p) sol fix
  have ep : P = 1-MvPolynomial.X (singlePrime p)*D := by rw [← e,sub_sub_cancel]
  let R (i : ι) := applyOp {p} P (u i)
  have mem (i : ι) : R i ∈ seedSpace := by
    unfold R
    rw [← widenAction hs ht h P (sol i).2.1,eq i]
    exact toSeed (expressionSpan ht p _)
  choose c pos bound using fun i => periodBudget (mem i)
  let t := ∏ i, c i
  have tp : 0 < t := Finset.prod_pos fun i _ => pos i
  refine ⟨t*(t+2),?_⟩
  intro n g ge
  rw [show t*(t+2)*p^n = t*p^n*(t+2) by ring]
  refine ⟨periodFactor (t*p^n) t,?_,periodShort (Nat.mul_le_mul_left _ (by omega)),?_⟩
  · intro z
    have := congrArg constantCoeff z
    simp [periodFactor,zero_pow (Nat.mul_pos tp (pow_pos hp.pos n)).ne'] at this
  intro i
  have inc : increment (u i) g =
      increment (applyOp {p} (sectionSum (singlePrime p) D n) (R i)) g := by
    unfold R
    rw [ep]
    exact incrementFormula hs (singlePrime p) D (sol i).2.1 n g ge
  rw [inc]
  have dvd : c i ∣ t := dvd_prod_of_mem c (mem_univ i)
  exact clearSingle hp ge (fun d hd dv => (bound i t t _ dvd (Nat.le_of_dvd tp dvd)
    (pow_pos hp.pos n) d hd dv).resolve_right tp.ne') _

theorem oneAxisContact (hp : p.Prime) (u : ι → Series)
    (sol : ∀ i, SolutionOn {p} (u i)) (fix : ∀ i, u i ∈ fixedMod p)
    (li : LinearIndependent K (cl ∘ u)) : contactList u :=
  zeroContact (S := {p}) (by simpa [PrimeSet]) (singlePrime p) u sol fix li
    (oneAxisClear hp u sol fix)
