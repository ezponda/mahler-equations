import Core.Weight174
noncomputable section
namespace II174.Orbit
open Polynomial IntermediateField
open scoped IntermediateField.algebraAdjoinAdjoin Classical
variable {C Ω : Type} [Field C] [Field Ω] [Algebra C Ω]

variable {x y t : Ω} {z : C} {Q N D M : ℕ}

theorem weight [Algebra.IsIntegral C⟮x⟯ Ω] (hx : Transcendental C x)
    (hz : IsPrimitiveRoot z Q) (τ : Ω ≃ₐ[C] Ω) (tx : τ x = algebraMap C Ω z*x)
    (b : Bounded C x D y) {j : ℕ} (ty : τ y = (algebraMap C Ω z)^j*y)
    (big : D*(mini C⟮x⟯ y).natDegree < Q) (i : ℕ) :
    let n := (mini C⟮x⟯ y).natDegree
    let a := (mini C⟮x⟯ y).coeff i
    ∃ (d : ℕ) (c : C), d ≤ D*(n-i) ∧ a = algebraMap C Ω c*x^d ∧
      (a ≠ 0 → z^d = z^(j*(n-i))) := by
  let n := (mini C⟮x⟯ y).natDegree
  have int : IsIntegral C⟮x⟯ y := Algebra.IsIntegral.isIntegral y
  obtain ⟨P,e,le⟩ := boundedCoeff hx b int i
  have zn := hz.ne_zero (by omega)
  have E := congrArg (fun p : Polynomial Ω => p.coeff i) (miniMove (y:=y) _ τ (fixesField τ zn tx))
  simp only [coeff_map,ty] at E
  rw [scale _ _ (pow_mem (IntermediateField.algebraMap_mem _ _) _)
    (pow_ne_zero _ ((_root_.map_ne_zero _).mpr zn)) int,← e,← pow_mul] at E
  have deg : P.natDegree < Q := le.trans_lt ((Nat.mul_le_mul_left D (Nat.sub_le _ _)).trans_lt big)
  obtain ⟨c,h,k⟩ := single hx hz P deg (j*(n-i)) (by rw [← tx,aeval_algHom_apply]; exact E)
  exact ⟨_,c,le,e.symm.trans h,fun a => k (e.symm ▸ a)⟩

theorem polyConst [IsAlgClosed C] {P : Polynomial Ω} (pn : P ≠ 0)
    (h : ∀ i, P.coeff i ∈ Set.range (algebraMap C Ω)) (e : P.eval y = 0) :
    y ∈ Set.range (algebraMap C Ω) := by
  obtain ⟨R,rfl⟩ := (mem_lifts _).mp ((lifts_iff_coeff_lifts _).mpr h)
  exact (IsAlgClosed.splits R).mem_range_of_isRoot (fun z => pn (by rw [z,Polynomial.map_zero])) e

theorem eigen [IsAlgClosed C] [Algebra.IsIntegral C⟮x⟯ Ω] (hx : Transcendental C x)
    (hz : IsPrimitiveRoot z Q) (τ : Ω ≃ₐ[C] Ω) (tx : τ x = algebraMap C Ω z*x)
    (b : Bounded C x D y) {j : ℕ} (ty : τ y = (algebraMap C Ω z)^j*y)
    (big : D*N*N < Q) (le : (mini C⟮x⟯ y).natDegree ≤ N)
    (div : (mini C⟮x⟯ y).natDegree ∣ M) (root : t^M = x) (tn : t ≠ 0) :
    ∃ (c : C) (k : ℕ), y = algebraMap C Ω c * t^k := by
  by_cases yn : y = 0
  · exact ⟨0,0,by simp [yn]⟩
  let P := mini C⟮x⟯ y
  let n := P.natDegree
  have int : IsIntegral C⟮x⟯ y := Algebra.IsIntegral.isIntegral y
  have pn : P ≠ 0 := Polynomial.map_ne_zero (minpoly.ne_zero int)
  have np : 0 < n := by simpa [n,P,mini] using minpoly.natDegree_pos int
  have p0 : P.coeff 0 ≠ 0 := by
    simp [P,mini,coeff_map,minpoly.coeff_zero_ne_zero int yn]
  change n ≤ N at le
  have sm : D*n < Q := (Nat.mul_le_mul_left D le).trans_lt
    ((Nat.le_mul_of_pos_right _ (np.trans_le le)).trans_lt big)
  obtain ⟨d,c,hd,_,ed⟩ := weight hx hz τ tx b ty sm 0
  simp only [Nat.sub_zero] at hd ed
  have zd : z^d = z^(j*n) := ed p0
  obtain ⟨r,er⟩ := div
  change M = n*r at er
  let v := t^(r*d)
  have vn : v ≠ 0 := pow_ne_zero _ tn
  have H (i : ℕ) : (P.scaleRoots v⁻¹).coeff i ∈ Set.range (algebraMap C Ω) := by
    rw [coeff_scaleRoots]
    by_cases h : P.coeff i = 0
    · exact ⟨0,by rw [h,zero_mul,map_zero]⟩
    obtain ⟨a,u,ha,ea,za⟩ := weight hx hz τ tx b ty sm i
    change a ≤ D*(n-i) at ha
    change P.coeff i = _ at ea
    have H1 : a ≤ D*N := ha.trans (Nat.mul_le_mul_left _ ((Nat.sub_le _ _).trans le))
    have H2 : d ≤ D*N := hd.trans (Nat.mul_le_mul_left _ le)
    have E : a*n = d*(n-i) := by
      apply hz.pow_inj ((Nat.mul_le_mul H1 le).trans_lt big)
        ((Nat.mul_le_mul H2 ((Nat.sub_le _ _).trans le)).trans_lt big)
      have Z : z^a = z^(j*(n-i)) := za h
      rw [pow_mul,pow_mul z d,Z,zd,← pow_mul,← pow_mul]
      ring_nf
    have R : x^a = v^(n-i) := by
      unfold v
      rw [← root,← pow_mul,← pow_mul,er]
      have K : n*r*a = r*d*(n-i) := by linear_combination r*E
      rw [K]
    exact ⟨u,by rw [ea,R,inv_pow,mul_assoc,mul_inv_cancel₀ (pow_ne_zero _ vn),mul_one]⟩
  have e : P.eval y = 0 := by unfold P mini;rw [eval_map];exact minpoly.aeval _ _
  obtain ⟨u,hu⟩ := polyConst (scaleRoots_ne_zero pn _) H
    (show (P.scaleRoots v⁻¹).eval (v⁻¹*y) = 0 by rw [scaleRoots_eval_mul,e,mul_zero])
  exact ⟨u,r*d,by change y = _ * v; rw [hu,mul_comm,← mul_assoc,mul_inv_cancel₀ vn,one_mul]⟩
