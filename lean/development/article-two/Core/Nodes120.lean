import Core.Place119
import Mathlib.Analysis.Normed.Unbundled.SpectralNorm
import Mathlib.RingTheory.Polynomial.IsIntegral
import Mathlib.FieldTheory.IsAlgClosed.Basic
noncomputable section
namespace II120
open II119 Polynomial
open scoped Classical
variable (p : ℕ) [hp : Fact p.Prime] {K L : Type} [Field K] [CharZero K]
  [IsAlgClosed K] [Algebra.IsAlgebraic ℚ K] [NormedField L] [NormedAlgebra ℚ_[p] L]
  [Algebra.IsAlgebraic ℚ_[p] L] (j : K →+* L)
theorem inRange (y : L) (h : ∃ f : K[X], f.Monic ∧ (f.map j).IsRoot y) : y ∈ Set.range j := by
  obtain ⟨f,m,z⟩ := h
  have a := (mem_roots (m.map j).ne_zero).mpr z
  rw [(IsAlgClosed.splits f).roots_map] at a
  obtain ⟨x,_,e⟩ := Multiset.mem_map.mp a
  exact ⟨x,e⟩

theorem descended (x : K) (i : ℕ) :
    algebraMap ℚ_[p] L ((minpoly ℚ_[p] (j x)).coeff i) ∈ Set.range j := by
  letI : CharZero L := ⟨fun a b e => Nat.cast_injective (R:=K) (j.injective (by simpa using e))⟩
  let f := minpoly ℚ x
  have mf : f.Monic := minpoly.monic (Algebra.IsIntegral.isIntegral _)
  have z : aeval (j x) (f.map (algebraMap ℚ ℚ_[p])) = 0 := by
    rw [aeval_map_algebraMap]
    change eval₂ (algebraMap ℚ L) (j x) f = _
    rw [show algebraMap ℚ L = j.comp (algebraMap ℚ K) from Subsingleton.elim _ _,
      ← eval₂_map,eval₂_at_apply,eval_map]
    exact (congrArg j (minpoly.aeval ℚ x)).trans (map_zero j)
  have u := isIntegral_coeff_of_dvd f _ mf (minpoly.monic
    (Algebra.IsIntegral.isIntegral (R:=ℚ_[p]) (j x))) (minpoly.dvd ℚ_[p] (j x) z) i
  obtain ⟨g,m,h⟩ := u
  refine inRange j _ ⟨g.map (algebraMap ℚ K),m.map _,?_⟩
  rw [IsRoot.def,map_map,show j.comp (algebraMap ℚ K) =
    (algebraMap ℚ_[p] L).comp (algebraMap ℚ ℚ_[p]) from Subsingleton.elim _ _,
    ← map_map,eval_map,eval₂_at_apply,eval_map]
  exact (congrArg (algebraMap ℚ_[p] L) h).trans (map_zero _)

theorem shrink (x : L) (h : ‖x‖ < 1) (i : ℕ) (hi : i < (minpoly ℚ_[p] x).natDegree) :
    ‖(minpoly ℚ_[p] x).coeff i‖ < 1 := by
  rw [NormedAlgebra.norm_eq_spectralNorm ℚ_[p]] at h
  have b := (le_ciSup (spectralValueTerms_bddAbove (minpoly ℚ_[p] x)) i).trans_lt h
  rw [spectralValueTerms_of_lt_natDegree _ hi] at b
  by_contra! e
  have g : (i:ℝ) < (minpoly ℚ_[p] x).natDegree := by exact_mod_cast hi
  exact b.not_ge (Real.one_le_rpow e (one_div_nonneg.mpr (sub_nonneg.mpr g.le)))

theorem constant (x : L) (h : ‖x‖ = 1) : ‖(minpoly ℚ_[p] x).coeff 0‖ = 1 := by
  have hm := minpoly.monic (Algebra.IsIntegral.isIntegral (R:=ℚ_[p]) x)
  rw [NormedAlgebra.norm_eq_spectralNorm ℚ_[p]] at h
  apply le_antisymm ((spectralValue_le_one_iff hm).mp h.le 0)
  rw [spectralNorm.spectralNorm_eq_norm_coeff_zero_rpow] at h
  by_contra! e
  have hn := minpoly.natDegree_pos (Algebra.IsIntegral.isIntegral (R:=ℚ_[p]) x)
  exact (Real.rpow_lt_one (norm_nonneg _) e (by positivity)).ne h
def emb := j.comp (base p j).subtype
theorem embInj : Function.Injective (emb p j) := by
  intro x y h
  exact Subtype.ext (j.injective h)

theorem localPoly (x : K) (h : ‖j x‖ ≤ 1) :
    ∃ P : Polynomial (base p j), P.Monic ∧
    P.map (emb p j) = (minpoly ℚ_[p] (j x)).map (algebraMap ℚ_[p] L) := by
  let m := minpoly ℚ_[p] (j x)
  have hm : m.Monic := minpoly.monic (Algebra.IsIntegral.isIntegral _)
  rw [NormedAlgebra.norm_eq_spectralNorm ℚ_[p]] at h
  have b := (spectralValue_le_one_iff hm).mp h
  have g : m.map (algebraMap ℚ_[p] L) ∈ lifts (emb p j) := by
    rw [lifts_iff_coeff_lifts]
    intro i
    rw [coeff_map]
    obtain ⟨a,e⟩ := descended p j x i
    have mem : a ∈ base p j := ⟨⟨m.coeff i,b i⟩,e.symm⟩
    exact ⟨⟨a,mem⟩,e⟩
  obtain ⟨P,e⟩ := (mem_lifts _).mp g
  exact ⟨P,monic_of_injective (embInj p j) (e.symm ▸ hm.map _),e⟩

theorem unit (x : base p j) (h : ‖emb p j x‖ = 1) : IsUnit x := by
  have a : ‖rep p j x‖ = 1 := by
    rw [PadicInt.norm_def,← norm_algebraMap' L]
    exact (congrArg norm (rep_eq p j x)).trans h
  obtain ⟨y,e⟩ := PadicInt.isUnit_iff.mpr a
  have z : j x.val * inc p L (y⁻¹:ℤ_[p]ˣ) = 1 := by
    rw [← rep_eq,← e,← map_mul,Units.mul_inv,map_one]
  let u : base p j := ⟨x.val⁻¹,by
    refine ⟨(y⁻¹:ℤ_[p]ˣ),?_⟩
    rw [map_inv₀];exact eq_inv_of_mul_eq_one_right z⟩
  exact isUnit_iff_exists_inv.mpr ⟨u,(embInj p j) (by
    rw [map_mul,map_one]
    change j x.val * j (x.val⁻¹) = 1
    rw [map_inv₀,← eq_inv_of_mul_eq_one_right z];exact z)⟩

theorem redZero (x : base p j) (h : ‖emb p j x‖ < 1) : residue p j x = 0 := by
  have a : ‖rep p j x‖ < 1 := by
    rw [PadicInt.norm_def,← norm_algebraMap' L]
    exact (congrArg norm (rep_eq p j x)).trans_lt h
  change PadicInt.toZMod (rep p j x) = 0
  rw [← RingHom.mem_ker,PadicInt.ker_toZMod,PadicInt.maximalIdeal_eq_span_p,Ideal.mem_span_singleton]
  exact (PadicInt.norm_lt_one_iff_dvd _).mp a
def good (b : Bool) (P : Polynomial (base p j)) :=
  P.Monic ∧ (b = true → P.map (residue p j) = X^P.natDegree) ∧
    (b = false → IsUnit (P.coeff 0))

theorem node (b : Bool) (x : K) (h : if b then ‖j x‖ < 1 else ‖j x‖ = 1) :
    ∃ P : Polynomial (base p j), good p j b P ∧ X - C x ∣ P.map (base p j).subtype := by
  obtain ⟨P,m,e⟩ := localPoly p j x (by split at h <;> exact h.le)
  have same (i : ℕ) : emb p j (P.coeff i) = algebraMap ℚ_[p] L ((minpoly ℚ_[p] (j x)).coeff i) := by
    simpa only [coeff_map] using congrArg (fun f => Polynomial.coeff f i) e
  have deg : P.natDegree = (minpoly ℚ_[p] (j x)).natDegree := by
    simpa only [natDegree_map_eq_of_injective (embInj p j),
      natDegree_map_eq_of_injective (algebraMap ℚ_[p] L).injective] using congrArg natDegree e
  refine ⟨P,⟨m,?_,?_⟩,?_⟩
  · intro v
    subst b
    simp at h
    ext i
    rw [coeff_map,coeff_X_pow]
    split
    · rename_i hi;rw [hi,m.coeff_natDegree,map_one]
    · rename_i hi
      rcases lt_or_gt_of_ne hi with l|l
      · apply redZero
        rw [same,norm_algebraMap']
        exact shrink p _ h i (deg ▸ l)
      · rw [coeff_eq_zero_of_natDegree_lt l,map_zero]
  · intro v
    subst b
    simp at h
    apply unit
    rw [same,norm_algebraMap']
    exact constant p _ h
  · rw [dvd_iff_isRoot,IsRoot.def]
    apply j.injective
    rw [← eval₂_at_apply,← eval_map,map_map,map_zero]
    change (P.map (emb p j)).eval (j x) = _
    rw [e,eval_map]
    exact minpoly.aeval _ _

theorem good.mul {b : Bool} {P Q : Polynomial (base p j)} (a : good p j b P)
    (c : good p j b Q) : good p j b (P*Q) := by
  refine ⟨a.1.mul c.1,fun v => ?_,fun v => ?_⟩
  · rw [Polynomial.map_mul,a.2.1 v,c.2.1 v,natDegree_mul a.1.ne_zero c.1.ne_zero,pow_add]
  · rw [coeff_zero_eq_eval_zero,eval_mul,← coeff_zero_eq_eval_zero,← coeff_zero_eq_eval_zero];exact (a.2.2 v).mul (c.2.2 v)

theorem family (b : Bool) (S : Finset K)
    (h : ∀ x ∈ S, if b then ‖j x‖ < 1 else ‖j x‖ = 1) (r : ℕ) :
    ∃ P : Polynomial (base p j), good p j b P ∧
      ∀ x ∈ S, (X - C x)^(r+1) ∣ P.map (base p j).subtype := by
  have one : good p j b 1 := by simp [good]
  induction S using Finset.induction_on with
  | empty => exact ⟨1,one,by simp⟩
  | @insert x S _ ih =>
    obtain ⟨P,u,v⟩ := node p j b x (h x (Finset.mem_insert_self _ _))
    obtain ⟨Q,w,t⟩ := ih (fun y hy => h y (Finset.mem_insert_of_mem hy))
    have pow (n : ℕ) : good p j b (P^n) := by
      induction n with
      | zero => simpa
      | succ n ih => rw [pow_succ];exact good.mul p j ih u
    refine ⟨P^(r+1)*Q,good.mul p j (pow _) w,?_⟩
    intro y hy
    rw [Polynomial.map_mul,Polynomial.map_pow]
    rcases Finset.mem_insert.mp hy with rfl|a
    · exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd v _) _
    · exact dvd_mul_of_dvd_right (t y a) _

theorem lemma31 (V W : Finset K) (v : ∀ x ∈ V, ‖j x‖ = 1)
    (w : ∀ x ∈ W, ‖j x‖ < 1) (r s : ℕ) :
    ∃ P Q : Polynomial (base p j), P.Monic ∧ Q.Monic ∧ IsUnit (P.coeff 0) ∧
      Q.map (residue p j) = X^Q.natDegree ∧
      (∀ x ∈ V, (X-C x)^(r+1) ∣ P.map (base p j).subtype) ∧
      (∀ x ∈ W, (X-C x)^(s+1) ∣ Q.map (base p j).subtype) := by
  obtain ⟨P,a,b⟩ := family p j false V (by simpa) r
  obtain ⟨Q,c,d⟩ := family p j true W (by simpa) s
  exact ⟨P,Q,a.1,c.1,a.2.2 rfl,c.2.1 rfl,b,d⟩
