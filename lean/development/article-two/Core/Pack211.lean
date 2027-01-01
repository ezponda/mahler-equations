import Core.Loss211
noncomputable section
namespace II211
open II111 II112 MvPolynomial Finset
open II115 (pack atIx inside)
open scoped Classical NumberField
variable {t D n P : ℕ} {R : Type} [CommRing R]
abbrev Rect (t D : ℕ) := ↥(simplex t D)
def ix (y : Rect t D) : Fin t →₀ ℕ := Finsupp.equivFunOnFinite.symm y.val
def ixQ (y : Rect t D × Fin n) : Option (Fin t) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => i.elim y.2.val y.1.val
theorem ix_inj : Function.Injective (ix (D:=D) (t:=t)) :=
  fun _ _ h => Subtype.ext (Finsupp.equivFunOnFinite.symm.injective h)
theorem ixQ_inj : Function.Injective (ixQ (D:=D) (t:=t) (n:=n)) := by
  intro u v h
  exact Prod.ext (Subtype.ext (funext fun i => DFunLike.congr_fun h (some i)))
    (Fin.ext (DFunLike.congr_fun h none))
theorem degPack (a : Rect t D → R) (hd : 0 < D) : (pack ix a).totalDegree < D := by
  apply Nat.lt_of_le_of_lt (m:=D-1) _ (by omega)
  rw [totalDegree]
  apply Finset.sup_le
  intro m hm
  obtain ⟨y,rfl⟩ := inside hm
  rw [Finsupp.sum_fintype _ _ (by simp)]
  exact Nat.le_pred_of_lt (mem.mp y.property)

theorem cover {p : MvPolynomial (Fin t) R} (h : p.totalDegree < D)
    {m : Fin t →₀ ℕ} (hm : m ∈ p.support) : ∃ y : Rect t D, ix y = m := by
  have a := (le_totalDegree hm).trans_lt h
  rw [Finsupp.sum_fintype _ _ (by simp)] at a
  exact ⟨⟨Finsupp.equivFunOnFinite m,mem.mpr a⟩,Finsupp.equivFunOnFinite.symm_apply_apply _⟩

theorem rectExt {p q : MvPolynomial (Fin t) R} (h : p.totalDegree < D)
    (k : q.totalDegree < D) (e : ∀ y : Rect t D, p.coeff (ix y) = q.coeff (ix y)) : p = q := by
  ext m
  by_cases a : m ∈ p.support
  · obtain ⟨y,rfl⟩ := cover h a; exact e y
  by_cases b : m ∈ q.support
  · obtain ⟨y,rfl⟩ := cover k b; exact e y
  rw [notMem_support_iff.mp a,notMem_support_iff.mp b]

abbrev Grid (t D n P : ℕ) := Rect t D → Fin n → Fin (P+1)
variable (E : Type) [Field E] [NumberField E]
def tab (a : Grid t D n P) := pack ixQ (fun y => ((a y.1 y.2).val:E))
theorem tabInj : Function.Injective (tab E (t:=t) (D:=D) (n:=n) (P:=P)) := by
  intro a b h
  ext i j
  have e := congrArg (fun Q : MvPolynomial (Option (Fin t)) E => Q.coeff (ixQ (i,j))) h
  simp only [tab,atIx ixQ_inj] at e
  exact_mod_cast e

omit [NumberField E] in
theorem spec (a : Grid t D n P) (x : E) :
    specialize x (tab E a) = pack ix (fun y => ∑ j, (a y j).val * x^j.val) := by
  unfold tab pack specialize
  rw [map_sum,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro i _
  rw [map_sum]
  apply sum_congr rfl
  intro j _
  rw [aeval_monomial,MvPolynomial.algebraMap_eq,monomial_eq,
    Finsupp.prod_fintype _ _ (by simp),Fintype.prod_option,
    Finsupp.prod_fintype _ _ (by simp)]
  simp [ixQ,ix,mul_assoc]


theorem tableBounds (a b : Grid t D n P) (ne : a ≠ b) :
    let Q := tab E a - tab E b
    Q ≠ 0 ∧ Q.support.card ≤ (simplex t D).card*n ∧ Q.degreeOf none ≤ n ∧
    (∀ m ∈ Q.support, wt m < D) ∧
    ∀ m ∈ Q.support, ∃ z : ℤ, Q.coeff m = (z:E) ∧ |(z:ℝ)| ≤ P := by
  let Q := tab E a - tab E b
  have sub : Q.support ⊆ (univ : Finset (Rect t D × Fin n)).image ixQ := by
    intro m hm
    apply mem_image.mpr
    by_cases h : m ∈ (tab E a).support
    · obtain ⟨i,e⟩ := inside h; exact ⟨i,mem_univ _,e⟩
    have g : m ∈ (tab E b).support := by
      by_contra v
      apply mem_support_iff.mp hm
      unfold Q;rw [coeff_sub,notMem_support_iff.mp h,notMem_support_iff.mp v,sub_zero]
    obtain ⟨i,e⟩ := inside g;exact ⟨i,mem_univ _,e⟩
  refine ⟨sub_ne_zero.mpr (mt (fun h => tabInj E h) ne),?_,degreeOf_le_iff.mpr ?_,?_,?_⟩
  · simpa [Rect] using (card_le_card sub).trans card_image_le
  · intro m hm
    obtain ⟨i,_,rfl⟩ := mem_image.mp (sub hm)
    exact i.2.isLt.le
  · intro m hm
    obtain ⟨i,_,rfl⟩ := mem_image.mp (sub hm)
    rw [wt,Finsupp.sum_fintype _ _ (by simp),Fintype.sum_option]
    simp only [Option.isSome_none,Bool.false_eq_true,ite_false,zero_add,Option.isSome_some,ite_true]
    exact mem.mp i.1.property
  · intro m hm
    obtain ⟨i,_,rfl⟩ := mem_image.mp (sub hm)
    refine ⟨((a i.1 i.2).val:ℤ)-(b i.1 i.2).val,?_,?_⟩
    · simp [tab,atIx ixQ_inj]
    · have h : |((a i.1 i.2).val:ℤ)-(b i.1 i.2).val| ≤ P := by rw [abs_le];omega
      exact_mod_cast h

open II114
variable {u V : ℕ}
abbrev Pair (t D u n P V : ℕ) := Inputs E (Rect t D) (Rect t (D-u)) n P V
def left (p : Fin n → 𝓞 E) (a : Grid t D n P) :=
  pack ix (fun y => ∑ j, ((a y j).val:𝓞 E)*p j)
def right (b : Rect t D → Idx E → Fin (V+1)) :=
  pack ix (fun y => digit E (b y))
def imagePoly (p : Fin n → 𝓞 E) (W : MvPolynomial (Fin t) (𝓞 E)) (a : Pair E t D u n P V) :=
  left E p a.1 - W * right E a.2
theorem imageDeg (p : Fin n → 𝓞 E) (W : MvPolynomial (Fin t) (𝓞 E)) (a : Pair E t D u n P V)
    (hu : W.totalDegree = u) (hd : u < D) :
    (imagePoly E p W a).totalDegree < D := by
  refine (totalDegree_sub _ _).trans_lt (max_lt (degPack _ (by omega)) ?_)
  refine (totalDegree_mul _ _).trans_lt ?_
  have h : (right E a.2).totalDegree < D-u := degPack _ (by omega)
  omega

theorem clearLeft (p : Fin n → 𝓞 E) (a : Grid t D n P) (x r : E)
    (hp : ∀ j, (p j:E) = r*x^j.val) :
    MvPolynomial.map (algebraMap (𝓞 E) E) (left E p a) = C r * specialize x (tab E a) := by
  rw [spec,left,pack,pack,map_sum,Finset.mul_sum]
  apply sum_congr rfl
  intro i _
  rw [map_monomial,map_sum,← smul_eq_C_mul,smul_monomial]
  congr 1
  rw [smul_eq_mul,Finset.mul_sum]
  apply sum_congr rfl
  intro j _
  rw [map_mul,map_natCast]
  change _ * (p j:E) = _
  rw [hp];ring

theorem extract (p : Fin n → 𝓞 E) (W : MvPolynomial (Fin t) (𝓞 E)) (a b : Pair E t D u n P V)
    (x r : E) (hr : r ≠ 0) (hp : ∀ j, (p j:E) = r*x^j.val)
    (hw : W ≠ 0) (ne : a ≠ b) (eq : imagePoly E p W a = imagePoly E p W b) :
    a.1 ≠ b.1 ∧ MvPolynomial.map (algebraMap (𝓞 E) E) W ∣
      specialize x (tab E a.1 - tab E b.1) := by
  unfold imagePoly at eq
  constructor
  · intro h
    rw [h] at eq
    have e : right E a.2 = right E b.2 := mul_left_cancel₀ hw (by linear_combination -eq)
    apply ne
    apply Prod.ext h
    funext y
    apply digit_inj E
    simpa only [right,atIx ix_inj] using congrArg (fun Q : MvPolynomial (Fin t) (𝓞 E) => Q.coeff (ix y)) e
  · have e : left E p a.1 - left E p b.1 = W * (right E a.2 - right E b.2) := by
      rw [mul_sub];linear_combination eq
    let ψ := MvPolynomial.map (algebraMap (𝓞 E) E) (σ:=Fin t)
    have g := congrArg ψ e
    unfold ψ at g
    rw [map_sub,map_mul,clearLeft E p _ x r hp,clearLeft E p _ x r hp,← mul_sub,← map_sub] at g
    refine ⟨C r⁻¹ * ψ (right E a.2 - right E b.2),?_⟩
    rw [mul_left_comm,← g,← mul_assoc,← map_mul,inv_mul_cancel₀ hr,map_one,one_mul]

theorem boxed (p : Fin n → 𝓞 E) (W : MvPolynomial (Fin t) (𝓞 E))
    (x r : E) (hr : r ≠ 0) (hp : ∀ j, (p j:E) = r*x^j.val)
    (hw : W ≠ 0) (hu : W.totalDegree = u) (hd : u < D)
    (N : ℕ) (bound : ∀ a : Pair E t D u n P V, ∀ y : Rect t D, ∀ i,
      |((coord E ((imagePoly E p W a).coeff (ix y)) i:ℤ):ℝ)| ≤ N)
    (cards : (2*N+1)^(Module.finrank ℚ E * Fintype.card (Rect t D)) <
      Fintype.card (Pair E t D u n P V)) :
    ∃ Q : MvPolynomial (Option (Fin t)) E,
      MvPolynomial.map (algebraMap (𝓞 E) E) W ∣ specialize x Q ∧ Q ≠ 0 ∧
      Q.support.card ≤ (simplex t D).card*n ∧ Q.degreeOf none ≤ n ∧
      (∀ m ∈ Q.support, wt m < D) ∧
      ∀ m ∈ Q.support, ∃ z : ℤ, Q.coeff m = (z:E) ∧ |(z:ℝ)| ≤ P := by
  obtain ⟨a,b,ne,h⟩ := collision E (fun a : Pair E t D u n P V =>
    fun y : Rect t D => (imagePoly E p W a).coeff (ix y)) N bound cards
  have eq := rectExt (imageDeg E p W a hu hd) (imageDeg E p W b hu hd) (congrFun h)
  obtain ⟨diff,dv⟩ := extract E p W a b x r hr hp hw ne eq
  exact ⟨_,dv,tableBounds E _ _ diff⟩
