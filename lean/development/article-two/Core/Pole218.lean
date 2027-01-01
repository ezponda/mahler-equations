import Core.Return176
import Core.Return172
import Core.Examples177
noncomputable section
namespace II218
open II106 II174 II175 II176 Polynomial
variable {K : Type} [Field K] {q l : ℕ} [IsAlgClosed K] [Fact l.Prime] [CharP K l]
theorem empty (hq : 3 ≤ q) (hc : Nat.Coprime q l) (x : Kˣ) (s : Finset Kˣ)
    (step : ∀ y : Kˣ, y^q ∈ s → y ≠ x → y ∈ s) (z : Kˣ) : z ∉ s := by
  classical
  have ht := rootCard (k := K) (by omega : 2 ≤ q) hc
  have : NeZero q := ⟨by omega⟩
  choose r hr using (fun a : ↥s => rootSurj (show 0 < q by omega) a.val)
  let t := insert x s
  let f : ↥s × rootsOfUnity q K → ↥t := fun a => ⟨r a.1 * a.2.val,by
    by_cases h : r a.1 * a.2.val = x
    · simp [t,h]
    apply Finset.mem_insert_of_mem
    apply step _ _ h
    rw [mul_pow,hr,(mem_rootsOfUnity _ _).mp a.2.property,mul_one]
    exact a.1.property⟩
  have inj : Function.Injective f := by
    rintro ⟨a,u⟩ ⟨b,v⟩ h
    have e : r a * u.val = r b * v.val := congrArg Subtype.val h
    have d := congrArg (· ^ q) e
    simp only [mul_pow,hr,(mem_rootsOfUnity _ _).mp u.property,
      (mem_rootsOfUnity _ _).mp v.property,mul_one] at d
    obtain rfl : a = b := Subtype.ext d
    exact Prod.ext rfl (Subtype.ext (mul_left_cancel e))
  have b := Nat.card_le_card_of_injective f inj
  rw [Nat.card_prod,ht] at b
  simp only [Nat.card_eq_fintype_card,Fintype.card_coe] at b
  intro hz
  have p := Finset.card_pos.mpr (show s.Nonempty from ⟨z,hz⟩)
  have a : t.card ≤ s.card + 1 := Finset.card_insert_le _ _
  nlinarith
omit [IsAlgClosed K] [Fact l.Prime] [CharP K l] in
private theorem natOrd (m : ℕ) (x : Kˣ) : ord (m:RatFunc K) x = 0 := by
  have E := ordRF (Polynomial.C (m:K)) x
  rw [rootMultiplicity_C] at E
  simpa [rf] using E

omit [IsAlgClosed K] [Fact l.Prime] [CharP K l] in
private theorem scaleOrd (m : ℕ) (n : (m:K) ≠ 0) (f : RatFunc K) (x : Kˣ) :
    ord ((m:RatFunc K)*f) x = ord f x := by
  have nz : (m : RatFunc K) ≠ 0 := by
    simpa using (_root_.map_ne_zero (algebraMap K (RatFunc K))).mpr n
  by_cases z : f = 0
  · rw [z,mul_zero]
  rw [ord_mul _ _ nz z,natOrd,zero_add]

theorem regular (hq : 3 ≤ q) (hc : Nat.Coprime q l) (qn : (q:K) ≠ 0) (x : Kˣ)
    (f : RatFunc K) (m : ℕ) (mn : (m:K) ≠ 0) (g : RatFunc K)
    (gr : ∀ y, 0 ≤ ord g y)
    (step : ∀ y, y ≠ x → 0 ≤ ord ((m:RatFunc K)*sig q f - g*f) y)
    (z : Kˣ) : 0 ≤ ord f z := by
  classical
  let s := (ord f).support.filter (fun y => ord f y < 0)
  have mem (y : Kˣ) : y ∈ s ↔ ord f y < 0 := by
    simp only [s,Finset.mem_filter,Finsupp.mem_support_iff]
    exact ⟨And.right,fun h => ⟨h.ne,h⟩⟩
  apply le_of_not_gt
  rw [← mem]
  apply empty hq hc x s
  intro y h hy
  rw [mem] at h ⊢
  by_contra! p
  have neg : ord ((m:RatFunc K)*sig q f) y < 0 := by
    rw [scaleOrd m mn,ordSig (by omega) qn]
    exact h
  have r : 0 ≤ ord (g*f) y := by
    by_cases gf : g*f = 0
    · rw [gf,ordZero]
    obtain ⟨ng,nf⟩ := mul_ne_zero_iff.mp gf
    rw [ord_mul _ _ ng nf]
    exact add_nonneg (gr _) p
  have b := step y hy
  rw [domSub neg (neg.trans_le r)] at b
  exact neg.not_ge b
theorem noSolve (hq : 3 ≤ q) (hc : Nat.Coprime q l) (qn : (q:K) ≠ 0)
    (A P : Polynomial K) (an : A ≠ 0) (pn : P ≠ 0)
    (x : Kˣ) (unique : ∀ y : Kˣ, y ≠ x → ¬ A.IsRoot (y:K)) (lt : P.rootMultiplicity (x:K) < A.rootMultiplicity (x:K))
    (m n : ℕ) (mn : (m:K) ≠ 0) (f : RatFunc K)
    (e : (m:RatFunc K)*sig q f - f = rf P / rf A + (n:RatFunc K)) : False := by
  have E (z : Kˣ) : ord (rf P / rf A) z =
      (P.rootMultiplicity (z:K) : ℚ) - A.rootMultiplicity (z:K) := ord_frac P A pn an z
  have H (z : Kˣ) : ord ((m:RatFunc K)*sig q f) z = ord f (z^q) := by
    rw [scaleOrd m mn,ordSig (by omega) qn]
  have regAll := regular hq hc qn x f m mn 1 (by intro y; simpa using (natOrd 1 y).ge) (by
    intro y hy
    rw [one_mul,e]
    apply regAdd _ (natOrd n y).ge
    rw [E,rootMultiplicity_eq_zero (unique y hy)]
    simp)
  · have h : ¬Pole f x ∧ ¬Pole f (x^q) := ⟨not_lt.mpr (regAll _),not_lt.mpr (regAll _)⟩
    have neg : ord (rf P / rf A) x < 0 := by
      rw [E,sub_neg]; exact_mod_cast lt
    have reg := regSub (a := (m:RatFunc K)*sig q f) (b := f) (x := x)
      (by rw [H]; exact le_of_not_gt h.2) (le_of_not_gt h.1)
    rw [e,domAdd neg (by rw [natOrd]; exact neg)] at reg
    exact neg.not_ge reg
end II218
