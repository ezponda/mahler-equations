import Core.Frozen
import Mathlib.RingTheory.PowerSeries.Inverse
noncomputable section
namespace II107
open II105 II106 PowerSeries
variable {K : Type} [Field K] [CharZero K]
def eqTo (k : ℕ) (f g : Germ K) :=
  ∀ r s n, n ≤ k → coeff n (hassePair r s f) = coeff n (hassePair r s g)
theorem contract (T : Germ K → Germ K) (z : eqTo 0 (T 0) 0)
    (step : ∀ k f g, eqTo k f g → eqTo (k+1) (T f) (T g)) :
    ∃! f, eqTo 0 f 0 ∧ f = T f := by
  let a := fun k : ℕ => T^[k] 0
  have recA (k) : a (k+1) = T (a k) := Function.iterate_succ_apply' T k 0
  have stable (k) : eqTo k (a (k+1)) (a k) := by
    induction k with
    | zero => exact z
    | succ k ih => simpa only [recA] using step k _ _ ih
  let f : Germ K := mk fun s => mk fun r => mk fun n => coeff n (hassePair r s (a n))
  have agree (k) : eqTo k f (a k) := by
    intro r s n hn
    simp only [f,hassePair,coeff_mk]
    induction k, hn using Nat.le_induction with
    | base => rfl
    | succ k h ih => exact ih.trans (stable k r s n h).symm
  have hf : f = T f := by
    ext s r n
    have hv := agree (n+1) r s n (by omega)
    rw [recA] at hv
    exact hv.trans
      (step n _ _ (agree n) r s n (by omega)).symm
  refine ⟨f,⟨agree 0,hf⟩,?_⟩
  rintro g ⟨hg,eg⟩
  have same (k) : eqTo k g (a k) := by
    induction k with
    | zero => exact hg
    | succ k ih => rw [eg,recA]; exact step k _ _ ih
  ext s r n
  exact (same n r s n le_rfl).trans (agree n r s n le_rfl).symm

variable {l q : ℕ} [Fact l.Prime] {I : Type} {G : I → Type} (t : Data l q I G)
theorem letter (i : I) (hq : 2 ≤ q) (d) (hd : d ∈ alphabet t i) : 1 < q*d := by
  have h : 0 < d := by
    simp only [alphabet,Finset.mem_insert] at hd
    rcases hd with rfl|rfl|hd
    · decide
    · exact (Fact.out : d.Prime).pos
    · exact Nat.zero_lt_of_lt (((t.ok i).2.2.2.1 d hd).1)
  exact lt_of_lt_of_le hq (Nat.le_mul_of_pos_right _ h)

def op (i : I) (x : K × K) (p : Germ K) (f : Germ K) :=
  p + ∑ d ∈ alphabet t i, branch t i x d * subst (q*d) f
theorem opStep (i : I) (x : K × K) (p : Germ K) (hq : 2 ≤ q)
    (k) (f g : Germ K) (h : eqTo k f g) :
    eqTo (k+1) (op t i x p f) (op t i x p g) := by
  intro r s n hn
  simp only [op,hassePair,map_add,map_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro d hd
  have hq' := letter t i hq d hd
  have nz : q*d ≠ 0 := by omega
  change coeff n (hassePair r s (_ * subst (q*d) f)) = coeff n (hassePair r s (_ * subst (q*d) g))
  simp only [II106.subst,dif_pos nz,hassePair_mul,hasse_expandParameters,map_sum]
  refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => ?_
  rw [coeff_mul,coeff_mul]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [coeff_expand,coeff_expand]
  have hm' := Finset.mem_antidiagonal.mp hm
  have lt : m.2 / (q*d) < k+1 := by
    rw [Nat.div_lt_iff_lt_mul (by omega)]
    nlinarith
  rw [h _ _ _ (Nat.le_of_lt_succ lt)]

def liftZ (p : PowerSeries K) : Germ K := C (C p)
def input (K : Type) [Field K] [CharZero K] (i : I) (g : G i) : PowerSeries K :=
  (liftP K ((1-Polynomial.X^(t.a i g))^(t.b i g))).toPowerSeries⁻¹ *
    (liftP K (t.p i g)).toPowerSeries

theorem denom (i : I) (g : G i) :
    constantCoeff (liftP K ((1-Polynomial.X^(t.a i g))^(t.b i g))).toPowerSeries = 1 := by
  have ha := ((t.ok i).2.2.2.2 g).2.2.1
  rw [Polynomial.constantCoeff_coe,Polynomial.coeff_zero_eq_eval_zero]
  simp [liftP,ha.ne']

theorem fixed (i : I) (x : K × K) (g : G i) (f : Germ K) :
    solves t i x g f ↔ eqTo 0 f 0 ∧ f = op t i x (liftZ (input t K i g)) f := by
  have dc := denom (K := K) t i g
  let D := (liftP K ((1-Polynomial.X^(t.a i g))^(t.b i g))).toPowerSeries
  have nz : constantCoeff D ≠ 0 := by rw [show constantCoeff D = 1 from dc]; exact one_ne_zero
  have inv : liftZ D⁻¹ * liftZ D = 1 := by
    simp only [liftZ,← map_mul,PowerSeries.inv_mul_cancel D nz,map_one]
  unfold solves op
  constructor
  · rintro ⟨h,e⟩
    refine ⟨?_,?_⟩
    · intro r s n hn
      obtain rfl := Nat.eq_zero_of_le_zero hn
      simpa [hassePair] using h r s
    · apply sub_eq_iff_eq_add.mp
      have ee := congrArg (fun y => liftZ D⁻¹ * y) e
      change liftZ D⁻¹ * (liftZ D * _) = _ at ee
      rw [← mul_assoc,inv,one_mul] at ee
      simpa only [input,liftZ,map_mul,D,constP] using ee
  · rintro ⟨h,e⟩
    refine ⟨fun r s => by simpa [hassePair] using h r s 0 le_rfl,?_⟩
    rw [sub_eq_iff_eq_add.mpr e]
    change liftZ D * liftZ (D⁻¹ * _) = _
    simp only [liftZ,← map_mul,← mul_assoc,PowerSeries.mul_inv_cancel D nz,one_mul,constP]

theorem unique (i : I) (x : K × K) (g : G i) (hq : 2 ≤ q) :
    ∃! f, solves t i x g f := by
  simp_rw [fixed]
  apply contract _ _ (opStep t i x _ hq)
  have hp := ((t.ok i).2.2.2.2 g).2.1
  have h0 : constantCoeff (input t K i g) = 0 := by
    rw [input,map_mul,Polynomial.constantCoeff_coe,show liftP K (t.p i g) = (t.p i g).map (algebraMap ℚ K) from rfl,Polynomial.coeff_map,
      Polynomial.coeff_zero_eq_eval_zero,hp,map_zero,mul_zero]
  have zero (n : ℕ) : II106.subst n (0 : Germ K) = 0 := by
    unfold II106.subst
    split <;> simp
  intro r s n hn
  obtain rfl := Nat.eq_zero_of_le_zero hn
  simp [op,zero,liftZ,hassePair,coeff_C,apply_ite,coeff_zero_eq_constantCoeff,h0]
