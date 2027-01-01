import ArticleOne.I4ContactoGrlexDivision
import ArticleOne.I4ContactoRotatedFirstIdentity

open ArticleI MvPolynomial Finset
open scoped Classical
namespace I4Contacto
noncomputable section

variable {Y : Type} [Fintype Y] {h d p k r : ℕ} {y : Y → Series}

omit [Fintype Y] in
private theorem varyingDegreeProd {I : Type} (s : Finset I)
    (F : I → Form Y) (cap : I → ℕ) {h : ℕ}
    (bounded : ∀ i ∈ s, Degrees h (cap i) (F i)) :
    Degrees (s.card*h) (∑ i ∈ s, cap i) (∏ i ∈ s, F i) := by
  induction s using Finset.induction_on with
  | empty => simp only [card_empty,zero_mul,sum_empty,prod_empty,← map_one (C (σ:=Option Y) (R:=K))]
             exact degreesConst _
  | @insert i t hi ih =>
    rw [prod_insert hi,sum_insert hi,card_insert_of_notMem hi,Nat.succ_mul,add_comm (t.card*h)]
    have ih' := ih (fun j hj => bounded j (mem_insert_of_mem hj))
    exact degreesMul (bounded i (mem_insert_self _ _)) ih'

omit [Fintype Y] in
/-- Rotation of a fixed coordinate with a polynomial denominator nonzero at zero. -/
theorem exactRotatedUnitCoordinate (g : Rot p) (fix : ∀ i, y i ∈ fixedMod p) (i : Y) (d : ℕ) :
    ∃ (m : ℕ) (u : Polynomial K) (F : ℕ → Form Y), u.eval 0 ≠ 0 ∧ ∀ l ≤ d, Degrees m l (F l) ∧
      aeval (assign PowerSeries.X y) (F l) = (u : Series) * rotate g (y i) ^ l := by
  obtain ⟨N,D,h0,eq⟩ := fix i g
  let A := inZ Y D * X (some i) + inZ Y N
  let b := D.natDegree + N.natDegree
  have deg : Degrees b 1 A := degreesAdd
    (degreesRaise (degreesMul (degreesInZ D) (degreesVariable i)) (by unfold b;omega) le_rfl)
    (degreesRaise (degreesInZ N) (by unfold b;omega) (by decide))
  have ev : aeval (assign PowerSeries.X y) A = (D:Series) * rotate g (y i) := by
    rw [show A = _ from rfl,map_add,map_mul,atFixedZ,atFixedZ,aeval_X,assign,← eq,mul_sub]
    ring
  refine ⟨b*d+D.natDegree*d,D^d,fun l => A^l * inZ Y D^(d-l),?_,?_⟩
  · rw [Polynomial.eval_pow]
    exact pow_ne_zero _ h0
  intro l le
  refine ⟨degreesRaise (degreesMul (degreesPow deg l) (degreesPow (degreesInZ D) (d-l)))
    (Nat.add_le_add (Nat.mul_le_mul_left _ le) (Nat.mul_le_mul_left _ (Nat.sub_le _ _)))
    (by simp),?_⟩
  rw [map_mul,map_pow,map_pow,ev,atFixedZ,Polynomial.coe_pow,mul_pow,mul_right_comm,← pow_add,Nat.add_sub_of_le le]

theorem exactRotatedUnitCoefficient (g : Rot p) (fix : ∀ i, y i ∈ fixedMod p) (hy : contactList y)
    (d : ℕ) :
    ∃ (m : ℕ) (u : Polynomial K), u.eval 0 ≠ 0 ∧ ∀ (h e : ℕ), e ≤ d → ∀ P : Form Y, P ≠ 0 → Degrees h e P →
      ∃ Q : Form Y, Q ≠ 0 ∧ Degrees (h+m) e Q ∧
        aeval (assign PowerSeries.X y) Q = (u : Series) * rotate g (aeval (assign PowerSeries.X y) P) := by
  choose b U F nz good using fun i => exactRotatedUnitCoordinate g fix i d
  let m := univ.sup b
  let u : Polynomial K := ∏ i, U i
  have unit : u.eval 0 ≠ 0 := by
    rw [show u = _ from rfl,Polynomial.eval_prod]
    exact prod_ne_zero_iff.mpr (fun i _ => nz i)
  have cast : (u : Series) = ∏ i, (U i : Series) :=
    map_prod Polynomial.coeToPowerSeries.ringHom U univ
  refine ⟨Fintype.card Y*m,u,unit,?_⟩
  intro h e ed P ne deg
  let T (a : Option Y →₀ ℕ) : Form Y :=
    C (P.coeff a * (rootVal p g)^a none) * X none ^ a none * ∏ i, F i (a (some i))
  have value : aeval (assign PowerSeries.X y) (∑ a ∈ P.support, T a) =
      (u : Series) * rotate g (aeval (assign PowerSeries.X y) P) := by
    rw [map_sum,testExpansion,map_sum,Finset.mul_sum]
    apply sum_congr rfl
    intro a ha
    unfold T
    rw [map_mul,map_mul,aeval_C,map_pow,aeval_X,assign,map_prod,map_smul]
    simp only [fun i => (good i _ ((coordBound deg ha i).trans ed)).2,prod_mul_distrib]
    change PowerSeries.C _ * _ * _  = (u : Series) * (_ • PowerSeries.rescale (rootVal p g) (_ * _))
    simp only [powers,PowerSeries.smul_eq_C_mul,map_mul,map_pow,rotate,map_prod,PowerSeries.rescale_X,mul_pow,LinearMap.coe_mk,AddHom.coe_mk]
    rw [cast]
    ring
  refine ⟨_,?_,?_,value⟩
  · intro z
    have hu : (u : Series) ≠ 0 := by
      rw [Ne,Polynomial.coe_eq_zero_iff]
      exact fun e => unit (by rw [e,Polynomial.eval_zero])
    rw [z,map_zero,eq_comm] at value
    have v := congrArg (rotate g⁻¹) ((mul_eq_zero.mp value).resolve_left hu)
    rw [← rotateMul,inv_mul_cancel,rotateOne,map_zero] at v
    obtain ⟨_,estimate⟩ := hy e
    obtain ⟨n,_,c⟩ := estimate h P ne deg
    exact c (by rw [v,map_zero])
  · apply degreesSum
    intro a ha
    have bd : Degrees h 0 (C (P.coeff a * (rootVal p g)^a none) * X none ^ a none : Form Y) :=
      degreesRaise (degreesMul (degreesConst (h:=0) (d:=0) _) (degreesPow degreesZ _))
        (by simpa using (deg a ha).1) (by simp)
    have t := varyingDegreeProd univ (fun i => F i (a (some i))) (fun i => a (some i)) (h:=m)
      (fun i _ => degreesRaise (good i _ ((coordBound deg ha i).trans ed)).1
        (show b i ≤ m from le_sup (mem_univ _)) le_rfl)
    rw [card_univ] at t
    have degree : (∑ i : Y, a (some i)) ≤ e := by
      have n := (deg a ha).2
      rw [Finsupp.degree_eq_sum,Fintype.sum_option] at n
      change a none + (∑ i : Y, a (some i)) ≤ e + a none at n
      omega
    exact degreesRaise (degreesMul bd t) (by omega) (by simpa only [zero_add] using degree)

omit [Fintype Y] in
private theorem fibrePrivateDegree {j : Fin (k+1)}
    {v : BlockExponent (k+1) (r+1)} {a : MixedExp Y r}
    (eq : blockExp j (privateExp a) = ⇑v) :
    inPrivateBlock j v ∧ v.degree = ∑ i : Fin (r+1), a (some (.inr i)) := by
  have value (u : Blocks (k+1) r) :
      v u = if u.1 = j then a (some (.inr u.2)) else 0 := by
    exact (congrFun eq u).symm
  refine ⟨fun u off => (value u).trans (ite_eq_right (fun e => (off e).elim)),?_⟩
  rw [Finsupp.degree_eq_sum,Fintype.sum_prod_type,sum_eq_single_of_mem j (mem_univ j)]
  · exact sum_congr rfl fun i _ => by rw [value]; simp
  · intro l _ hl
    exact sum_eq_zero fun i _ => (value (l,i)).trans (ite_eq_right (fun e => (hl e).elim))

private theorem exactFibreDegrees {P : Form (Y ⊕ Fin (r+1))} (deg : Degrees h d P)
    (j : Fin (k+1)) (v : BlockExponent (k+1) (r+1)) :
    Degrees h (d-v.degree) (fibrePoly P j (⇑v)) := by
  apply degreesSum
  intro a ha i hi
  have e : fixedExp a = i := by
    by_contra v
    exact mem_support_iff.mp hi (by simp [coeff_monomial,v])
  subst i
  obtain ⟨le,t⟩ := deg a (mem_filter.mp ha).1
  have size := (fibrePrivateDegree (mem_filter.mp ha).2).2
  rw [Finsupp.degree_eq_sum,Fintype.sum_option,Fintype.sum_sum_type] at t
  rw [Finsupp.degree_eq_sum,Fintype.sum_option]
  change a none + ((∑ i : Y, a (some (.inl i))) + ∑ i : Fin (r+1), a (some (.inr i))) ≤
    d + a none at t
  change _ ∧ a none + (∑ i : Y, a (some (.inl i))) ≤ (d-v.degree) + a none
  exact ⟨le,by omega⟩

omit [Fintype Y] in
private theorem coeffOfColumnSum {X : Type} (t : Finset (X →₀ ℕ)) (F : (X →₀ ℕ) → Form Y)
    (u : X →₀ ℕ) :
    (∑ v ∈ t, monomial v (F v)).coeff u = if u ∈ t then F u else 0 := by
  rw [coeff_sum]
  by_cases hu : u ∈ t
  · rw [sum_eq_single_of_mem u hu]
    · simp [coeff_monomial,hu]
    · intro v _ ne
      simp [coeff_monomial,ne]
  · rw [ite_eq_right (fun e => (hu e).elim)]
    apply sum_eq_zero
    intro v hv
    have ne : v ≠ u := fun eq => hu (eq ▸ hv)
    simp [coeff_monomial,ne]

set_option maxHeartbeats 2000000 in
/-- Each polynomial block is the actual rotation, with the original joint
degree bound in the fixed and private variables. -/
theorem exactRotatedBlockEquations (g : Fin (k+1) → Rot p) (fix : ∀ i, y i ∈ fixedMod p)
    (hy : contactList y) (f : Fin (r+1) → Series) (d : ℕ) :
    let J := Blocks (k+1) r
    let ψ : PrivatePolynomial Y (Blocks (k+1) r) →+* Series :=
      eval₂Hom (aeval (assign PowerSeries.X y)).toRingHom (privateRows g f)
    ∃ (m : ℕ) (U : Fin (k+1) → Polynomial K), (∀ j, (U j).eval 0 ≠ 0) ∧
      ∀ (H : ℕ) (P : Form (Y ⊕ Fin (r+1))), Degrees H d P →
        (∃ a ∈ P.support, ∃ i, a (some (.inr i)) ≠ 0) →
        ∃ E : Fin (k+1) → PrivatePolynomial Y J,
          (∀ j, BlockEquation j (H+m) d (E j)) ∧
          (∀ j v, v ∈ (E j).support → Degrees (H+m) (d-v.degree) ((E j).coeff v)) ∧
          ∀ j, ψ (E j) = (U j : Series) * rotate (g j)
            (aeval (assign PowerSeries.X (Sum.elim y f)) P) := by
  choose b U unit rotateCoeff using fun j => exactRotatedUnitCoefficient (g j) fix hy d
  refine ⟨univ.sup b,U,unit,?_⟩
  intro H P deg active
  let J := Blocks (k+1) r
  let lift : (J → ℕ) ↪ BlockExponent (k+1) (r+1) := Finsupp.equivFunOnFinite.symm.toEmbedding
  let inputs (j : Fin (k+1)) := P.support.image (blockExp j ∘ privateExp)
  let t (j : Fin (k+1)) := (inputs j).map lift
  have fibre (j : Fin (k+1)) (v : BlockExponent (k+1) (r+1)) (hv : v ∈ t j) :
      ∃ a ∈ P.support, blockExp j (privateExp a) = ⇑v := by
    obtain ⟨w,hw,rfl⟩ := mem_map.mp hv
    obtain ⟨a,ha,e⟩ := mem_image.mp hw
    exact ⟨a,ha,e⟩
  have info (j : Fin (k+1)) (v : BlockExponent (k+1) (r+1)) (hv : v ∈ t j) :
      inPrivateBlock j v ∧ v.degree ≤ d := by
    obtain ⟨a,ha,e⟩ := fibre j v hv
    obtain ⟨block,size⟩ := fibrePrivateDegree (Y:=Y) e
    have cap := (deg a ha).2
    rw [Finsupp.degree_eq_sum,Fintype.sum_option,Fintype.sum_sum_type] at cap
    change a none + ((∑ i : Y, a (some (.inl i))) + ∑ i : Fin (r+1), a (some (.inr i))) ≤
      d + a none at cap
    exact ⟨block,by omega⟩
  have existence (j : Fin (k+1)) (v : BlockExponent (k+1) (r+1)) (hv : v ∈ t j) :=
    rotateCoeff j H (d-v.degree) (Nat.sub_le ..) (fibrePoly P j (⇑v))
      (by obtain ⟨a,ha,e⟩ := fibre j v hv; rw [← e]; exact fibreNonzero ha j)
      (exactFibreDegrees deg j v)
  choose! Q nz bound val using existence
  let E (j : Fin (k+1)) : PrivatePolynomial Y J := ∑ v ∈ t j, monomial v (Q j v)
  have support (j : Fin (k+1)) (v : BlockExponent (k+1) (r+1)) :
      v ∈ (E j).support ↔ v ∈ t j := by
    rw [mem_support_iff,show (E j).coeff v = _ from coeffOfColumnSum (t j) (Q j) v]
    by_cases hv : v ∈ t j
    · simp [hv,nz j v hv]
    · simp [hv]
  have coeff (j : Fin (k+1)) (v : BlockExponent (k+1) (r+1)) (hv : v ∈ t j) :
      (E j).coeff v = Q j v := by
    rw [show (E j).coeff v = _ from coeffOfColumnSum (t j) (Q j) v]
    simp [hv]
  have bound' (j : Fin (k+1)) (v : BlockExponent (k+1) (r+1)) (hv : v ∈ (E j).support) :
      Degrees (H+univ.sup b) (d-v.degree) ((E j).coeff v) := by
    have inside := (support j v).mp hv
    rw [coeff j v inside]
    exact degreesRaise (bound j v inside) (Nat.add_le_add_left (le_sup (mem_univ j)) _) le_rfl
  refine ⟨E,?_,bound',?_⟩
  · intro j
    refine ⟨?_,?_⟩
    · obtain ⟨a,ha,i,hi⟩ := active
      let v := lift (blockExp j (privateExp a))
      refine ⟨v,(support j v).mpr (mem_map.mpr ⟨_,mem_image_of_mem _ ha,rfl⟩),?_⟩
      intro e
      apply hi
      have ev := congrArg (fun w : BlockExponent (k+1) (r+1) => w (j,i)) e
      simpa [v,lift,blockExp,privateExp] using ev
    · intro v hv
      obtain ⟨inBlock,size⟩ := info j v ((support j v).mp hv)
      exact ⟨inBlock,size,degreesRaise (bound' j v hv) le_rfl (Nat.sub_le ..)⟩
  · intro j
    let ψ : PrivatePolynomial Y (Blocks (k+1) r) →+* Series :=
      eval₂Hom (aeval (assign PowerSeries.X y)).toRingHom (privateRows g f)
    change ψ (E j) = _
    rw [show E j = _ from rfl,map_sum,show t j = _ from rfl,sum_map]
    rw [← fibreSum y f P j,map_sum,Finset.mul_sum]
    apply sum_congr rfl
    intro w hw
    have hv : lift w ∈ t j := mem_map.mpr ⟨w,hw,rfl⟩
    change eval₂Hom (aeval (R:=K) (assign PowerSeries.X y)).toRingHom (privateRows g f)
      (monomial (lift w) (Q j (lift w))) = _
    rw [eval₂Hom_monomial,Finsupp.prod_fintype _ _ (by simp)]
    change aeval (assign PowerSeries.X y) (Q j (lift w)) * powers (privateRows g f) w = _
    rw [val j (lift w) hv]
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hw
    rw [Function.comp_apply,powersBlock,mul_assoc]
    have eq : (fun i => blockExp j (privateExp a) (j,i)) = fun i => privateExp a (some i) := by
      funext i
      simp [blockExp]
    rw [eq]
    exact congrArg ((U j : Series) * ·) (map_mul (PowerSeries.rescale (rootVal p (g j))) _ _).symm

end
end I4Contacto
