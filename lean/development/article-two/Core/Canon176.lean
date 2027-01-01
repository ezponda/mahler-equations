import Core.Defs175
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
noncomputable section
namespace II176
open II106 Finsupp
variable {k : Type} [Field k] {l q m n : ℕ}

def W (q : ℕ) : (kˣ →₀ ℚ) →ₗ[ℚ] (kˣ →₀ ℚ) := lmapDomain ℚ ℚ (· ^ q)
def delta (q : ℕ) : (kˣ →₀ ℚ) →ₗ[ℚ] (kˣ →₀ ℚ) :=
  (q:ℚ) • LinearMap.id - W q

theorem finiteOrbit [Fact l.Prime] [Algebra (ZMod l) k] [Algebra.IsAlgebraic (ZMod l) k]
    (x : kˣ) : (Set.range fun i : ℕ => x^i).Finite := by
  let S := Algebra.adjoin (ZMod l) ({(x:k)} : Set k)
  have ha := Algebra.IsAlgebraic.isAlgebraic (R := ZMod l) (x:k)
  let : Module.Finite (ZMod l) S := Algebra.finite_adjoin_simple_of_isIntegral ha.isIntegral
  let : Finite S := Module.finite_of_finite (ZMod l)
  have fin : (S : Set k).Finite := Set.toFinite _
  apply (fin.preimage (Set.injOn_of_injective Units.val_injective)).subset
  rintro _ ⟨i,rfl⟩
  change ((↑(x^i) : k) ∈ S)
  rw [Units.val_pow_eq_pow_val]
  exact S.pow_mem (Algebra.subset_adjoin (Set.mem_singleton _)) _

theorem orbit [Fact l.Prime] [Algebra (ZMod l) k] [Algebra.IsAlgebraic (ZMod l) k]
    (q : ℕ) (d : kˣ →₀ ℚ) :
    (Set.range fun i : ℕ => ((W q)^i) d).Finite := by
  induction d using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb =>
    apply (ha.image2 (· + ·) hb).subset
    rintro _ ⟨i,rfl⟩
    simp only [map_add]
    exact ⟨_,⟨i,rfl⟩,_,⟨i,rfl⟩,rfl⟩
  | single x a =>
    apply ((finiteOrbit (l:=l) x).image (fun z => single z a)).subset
    rintro _ ⟨i,rfl⟩
    refine ⟨_,⟨q^i,rfl⟩,?_⟩
    induction i with
    | zero => simp
    | succ i ih =>
      simp only at ih ⊢
      rw [pow_succ' (W q),Module.End.mul_apply,← ih,pow_succ,pow_mul]
      simp [W]

variable [hp : Fact l.Prime] [ak : Algebra (ZMod l) k] [alg : Algebra.IsAlgebraic (ZMod l) k]
include hp alg in
theorem repeatW (hq : 2 ≤ q) (d : kˣ →₀ ℚ) :
    ∃ i j : ℕ, (q:ℚ)^i ≠ (q:ℚ)^j ∧ (W q^i) d = (W q^j) d := by
  let f := fun i : ℕ => (W q^i) d
  let : Finite (Set.range f) := (orbit (l:=l) q d).to_subtype
  obtain ⟨i,j,h,e⟩ := Finite.exists_ne_map_eq_of_infinite (Set.rangeFactorization f)
  exact ⟨i,j,(pow_right_strictMono₀ (by exact_mod_cast (show 1 < q from hq) : (1:ℚ) < q)).injective.ne h,
    congrArg Subtype.val e⟩

include hp alg in
theorem deltaZero (hq : 2 ≤ q) (u : kˣ →₀ ℚ) (e : W q u = (q:ℚ) • u) : u = 0 := by
  have it (i : ℕ) : (W q^i) u = (q:ℚ)^i • u := by
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ',Module.End.mul_apply,ih,map_smul,e,smul_smul,pow_succ]
  obtain ⟨i,j,h,eq⟩ := repeatW (l:=l) hq u
  rw [it,it] at eq
  exact (smul_eq_zero.mp (show ((q:ℚ)^i-(q:ℚ)^j) • u = 0 by rw [sub_smul,eq,sub_self])).resolve_left
    (sub_ne_zero.mpr h)

include hp alg in
theorem deltaOnto (hq : 2 ≤ q) (d : kˣ →₀ ℚ) : ∃ u, delta q u = d := by
  have it (i : ℕ) : ∃ v, delta q v = (q:ℚ)^i • d - (W q^i) d := by
    induction i with
    | zero => exact ⟨0,by simp⟩
    | succ i ih =>
      obtain ⟨v,hv⟩ := ih
      refine ⟨(q:ℚ) • v + (W q^i) d,?_⟩
      rw [map_add,map_smul,hv,smul_sub,smul_smul,pow_succ' (q:ℚ),pow_succ' (W q),Module.End.mul_apply]
      simp only [delta, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply]
      abel
  obtain ⟨i,j,h,eq⟩ := repeatW (l:=l) hq d
  obtain ⟨v,hv⟩ := it i
  obtain ⟨w,hw⟩ := it j
  refine ⟨((q:ℚ)^i-(q:ℚ)^j)⁻¹ • (v-w),?_⟩
  rw [map_smul,map_sub,hv,hw,eq,sub_sub_sub_cancel_right,← sub_smul,inv_smul_smul₀ (sub_ne_zero.mpr h)]

theorem finitePull (hm : 0 < m) (d : kˣ →₀ ℚ) :
    (Function.support (fun y : kˣ => d (y^m))).Finite := by
  have fin (a : kˣ) : {y : kˣ | y^m = a}.Finite := by
    apply ((Polynomial.finite_setOfPred_isRoot (Polynomial.X_pow_sub_C_ne_zero hm (a:k))).preimage
      (Set.injOn_of_injective Units.val_injective)).subset
    intro y hy
    change y^m = a at hy
    subst a
    simp [Polynomial.IsRoot]
  apply (d.support.finite_toSet.biUnion (fun a _ => fin a)).subset
  intro y hy
  exact Set.mem_biUnion (mem_support_iff.mpr hy) rfl

def pull (m : ℕ) (d : kˣ →₀ ℚ) : kˣ →₀ ℚ :=
  if hm : 0 < m then ofSupportFinite _ (finitePull hm d) else 0
theorem pull_apply (hm : 0 < m) (d : kˣ →₀ ℚ) (y : kˣ) : pull m d y = d (y^m) := by
  rw [pull,dite_eq_left hm]
  rfl

section Fibres
variable [NeZero q]
local instance rootFin (k : Type) [Field k] (q : ℕ) [NeZero q] : Fintype (rootsOfUnity q k) :=
  Fintype.ofFinite _

theorem fibre (d : kˣ →₀ ℚ) (x : kˣ) :
    W q d (x^q) = ∑ z : rootsOfUnity q k, d (x*z.val) := by
  classical
  induction d using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add,Finsupp.add_apply,ha,hb]; simp [Finset.sum_add_distrib]
  | single a b =>
    simp only [W,lmapDomain_apply,mapDomain_single,single_apply]
    by_cases h : a^q = x^q
    · let z : rootsOfUnity q k := ⟨x⁻¹*a,(mem_rootsOfUnity _ _).mpr (by rw [mul_pow,inv_pow,h,inv_mul_cancel])⟩
      rw [ite_eq_left h,Finset.sum_eq_single z]
      · simp [z]
      · intro w _ hw
        apply ite_eq_right
        intro e
        apply hw
        apply Subtype.ext
        change w.val = x⁻¹*a
        rw [e,inv_mul_cancel_left]
      · simp
    · rw [ite_eq_right h]
      symm
      apply Finset.sum_eq_zero
      intro z _
      apply ite_eq_right
      intro e
      exact h (by rw [e,mul_pow,(mem_rootsOfUnity _ _).mp z.property,mul_one])

variable [IsAlgClosed k]
theorem rootSurj (hm : 0 < m) (x : kˣ) : ∃ y : kˣ, y^m = x := by
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq (x:k) hm
  have hn : z ≠ 0 := by
    rintro rfl
    rw [zero_pow hm.ne'] at hz
    exact x.ne_zero hz.symm
  exact ⟨Units.mk0 z hn,Units.ext (by simpa using hz)⟩

theorem Wpull (card : Nat.card (rootsOfUnity q k) = q)
    (d : kˣ →₀ ℚ) : W q (pull q d) = (q:ℚ) • d := by
  ext x
  obtain ⟨y,rfl⟩ := rootSurj (NeZero.pos q) x
  rw [fibre]
  have e (z : rootsOfUnity q k) : pull q d (y*z.val) = d (y^q) := by
    rw [pull_apply (NeZero.pos q),mul_pow,(mem_rootsOfUnity _ _).mp z.property,mul_one]
  simp only [e,Finset.sum_const,Finset.card_univ,← Nat.card_eq_fintype_card,card,nsmul_eq_mul,Finsupp.smul_apply,smul_eq_mul]

theorem Wcomm (card : Nat.card (rootsOfUnity q k) = q) (hm : 0 < m) (hc : Nat.Coprime m q)
    (d : kˣ →₀ ℚ) : W q (pull m d) = pull m (W q d) := by
  ext x
  obtain ⟨y,rfl⟩ := rootSurj (NeZero.pos q) x
  rw [fibre,pull_apply hm,← pow_mul,mul_comm q,pow_mul,fibre]
  have cp : (Nat.card (rootsOfUnity q k)).Coprime m := by rw [card]; exact hc.symm
  apply Finset.sum_equiv (powCoprime cp) (by simp)
  intro z _
  rw [powCoprime_apply,pull_apply hm,mul_pow]
  rfl

end Fibres

def Normal (q : ℕ) (d c : kˣ →₀ ℚ) : Prop :=
  W q c = 0 ∧ cob q (fun y => d y - c y)

open Classical in
def canon (q : ℕ) (d : kˣ →₀ ℚ) : kˣ →₀ ℚ :=
  if h : ∃ c, Normal q d c then h.choose else 0

variable [IsAlgClosed k] [CharP k l]

omit ak alg in
theorem rootCard (hq : 2 ≤ q) (hc : Nat.Coprime q l) :
    Nat.card (rootsOfUnity q k) = q := by
  let : NeZero q := ⟨by omega⟩
  let : NeZero (q:k) := ⟨fun h => hp.out.coprime_iff_not_dvd.mp hc.symm
    ((CharP.cast_eq_zero_iff k l q).mp h)⟩
  obtain ⟨z,hz⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot k q
  exact hz.card_rootsOfUnity

include hp alg in
theorem normalCanon (hq : 2 ≤ q) (hc : Nat.Coprime q l) (d : kˣ →₀ ℚ) :
    Normal q d (canon q d) := by
  let : NeZero q := ⟨by omega⟩
  obtain ⟨u,h⟩ := deltaOnto (l:=l) hq (W q d)
  have ex : ∃ c, Normal q d c := by
    refine ⟨d - (pull q u - u),?_,u,fun y => ?_⟩
    · rw [map_sub,map_sub,Wpull (rootCard hq hc),← h]
      exact sub_self _
    · simp [pull_apply (NeZero.pos q)]
  rw [canon,dite_eq_left ex]
  exact ex.choose_spec

include hp alg in
theorem uniqueNormal (hq : 2 ≤ q) (hc : Nat.Coprime q l) {d a b : kˣ →₀ ℚ}
    (ha : Normal q d a) (hb : Normal q d b) : a = b := by
  let : NeZero q := ⟨by omega⟩
  obtain ⟨ea,u,hu⟩ := ha
  obtain ⟨eb,v,hv⟩ := hb
  have e : a-b = pull q (v-u) - (v-u) := by
    ext y
    simp only [Finsupp.sub_apply,pull_apply (NeZero.pos q)]
    linear_combination hv y - hu y
  have z := congrArg (W q) e
  rw [map_sub,ea,eb,sub_zero,map_sub,Wpull (rootCard hq hc)] at z
  have eq := deltaZero (l:=l) hq (v-u) (sub_eq_zero.mp z.symm).symm
  apply sub_eq_zero.mp
  rw [e,eq]
  ext y
  simp [pull_apply (NeZero.pos q)]

include hp alg in
theorem normalIff (hq : 2 ≤ q) (hc : Nat.Coprime q l) {d a : kˣ →₀ ℚ}
    (ha : Normal q d a) : cob q d ↔ a = 0 := by
  constructor
  · intro h
    apply uniqueNormal hq hc ha
    exact ⟨map_zero _,by simpa using h⟩
  · rintro rfl
    simpa using ha.2

omit ak alg in
theorem normalPull (hq : 2 ≤ q) (hc : Nat.Coprime q l) {d a : kˣ →₀ ℚ}
    (hm : valid l q m) (ha : Normal q d a) : Normal q (pull m d) (pull m a) := by
  let : NeZero q := ⟨by omega⟩
  obtain ⟨e,u,hu⟩ := ha
  refine ⟨?_,pull m u,fun y => ?_⟩
  · rw [Wcomm (rootCard hq hc) hm.1 (Nat.Coprime.of_dvd_right (dvd_mul_right q l) hm.2),e]
    ext y
    simp [pull_apply hm.1]
  · simp only [pull_apply hm.1,hu,← pow_mul,mul_comm q m]

include hp alg in
theorem canon_one (hq : 2 ≤ q) (hc : Nat.Coprime q l) (d : kˣ →₀ ℚ) (hm : valid l q m) :
    cob q (fun y => d (y^m)) ↔ canon q d = 0 := by
  have eq := normalIff hq hc (normalPull hq hc hm (normalCanon hq hc d))
  have fe : ⇑(pull m d) = fun y => d (y^m) := funext (pull_apply hm.1 d)
  rw [← fe,eq]
  constructor
  · intro h
    ext x
    obtain ⟨y,rfl⟩ := rootSurj hm.1 x
    rw [← pull_apply hm.1,h]
    rfl
  · intro h
    ext y
    rw [pull_apply hm.1,h]
    rfl

theorem normalSub {d a e b : kˣ →₀ ℚ} (ha : Normal q d a) (hb : Normal q e b)
    (r : ℚ) : Normal q (d-r • e) (a-r • b) := by
  obtain ⟨ea,u,hu⟩ := ha
  obtain ⟨eb,v,hv⟩ := hb
  refine ⟨by rw [map_sub,map_smul,ea,eb,smul_zero,sub_zero],u-r • v,fun y => ?_⟩
  simp only [Finsupp.sub_apply,Finsupp.smul_apply,smul_eq_mul]
  linear_combination hu y - r * hv y

include hp alg in
theorem canon_pair (hq : 2 ≤ q) (hc : Nat.Coprime q l) (d e : kˣ →₀ ℚ)
    (hm : valid l q m) (hn : valid l q n) (r : ℚ) :
    cob q (fun y => d (y^m)-r*e (y^n)) ↔ ∀ y, canon q d (y^m) = r*canon q e (y^n) := by
  have eq := normalIff hq hc (normalSub (normalPull hq hc hm (normalCanon hq hc d))
    (normalPull hq hc hn (normalCanon hq hc e)) r)
  have fe : ⇑(pull m d-r • pull n e) = fun y => d (y^m)-r*e (y^n) := by
    funext y
    simp [pull_apply hm.1,pull_apply hn.1]
  rw [← fe,eq,sub_eq_zero,Finsupp.ext_iff]
  simp [pull_apply hm.1,pull_apply hn.1]

end II176
