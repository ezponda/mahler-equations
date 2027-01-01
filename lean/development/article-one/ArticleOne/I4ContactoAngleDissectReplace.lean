import ArticleOne.I4ContactoAngleDissectLower
import Mathlib.MeasureTheory.Group.Measure
open Real MeasureTheory Set
open scoped ENNReal
namespace I4Contacto.Angles
noncomputable section

def copyTriangle (par : Triangle) (Q : ℝ) (T : Triangle) : Triangle :=
  ⟨par.c-par.leg+(par.leg/Q)*T.c,par.v+(par.leg/Q)*T.v,(par.leg/Q)*T.leg⟩

def toUnit (par : Triangle) (Q : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  ((par.leg/Q)⁻¹*(z.1-(par.c-par.leg)),(par.leg/Q)⁻¹*(z.2-par.v))

lemma transformPos (par T : Triangle) {Q : ℝ} (p : 0 < par.leg/Q) (z : ℝ × ℝ) :
    z ∈ posSet (copyTriangle par Q T) ↔ toUnit par Q z ∈ posSet T := by
  let s := par.leg/Q
  have a : T.c < s⁻¹*(z.1-(par.c-par.leg)) ↔ par.c-par.leg+s*T.c < z.1 := by
    have ps : 0 < s := p
    rw [inv_mul_eq_div,lt_div_iff₀ ps]
    constructor <;> intro h <;> linarith only [h,show s*T.c=T.c*s by ring]
  have b : s*(s⁻¹*(z.2-par.v)-T.v) = z.2-(par.v+s*T.v) := by
    rw [mul_sub,← mul_assoc,mul_inv_cancel₀ p.ne',one_mul]
    ring
  have c : s*(T.leg-(s⁻¹*(z.1-(par.c-par.leg))-T.c)) =
      s*T.leg-(z.1-(par.c-par.leg+s*T.c)) := by
    rw [mul_sub,mul_sub,← mul_assoc,mul_inv_cancel₀ p.ne',one_mul]
    ring
  change par.c-par.leg+s*T.c < z.1 ∧ |z.2-(par.v+s*T.v)| < s*T.leg-(z.1-(par.c-par.leg+s*T.c)) ↔
    T.c < s⁻¹*(z.1-(par.c-par.leg)) ∧ |s⁻¹*(z.2-par.v)-T.v| < T.leg-(s⁻¹*(z.1-(par.c-par.leg))-T.c)
  rw [← a,← b,← c,abs_mul,abs_of_pos p]
  exact and_congr_right (fun _ => ⟨fun h => lt_of_mul_lt_mul_left h p.le,
    fun h => mul_lt_mul_of_pos_left h p⟩)

lemma transformNeg (par T : Triangle) {Q : ℝ} (p : 0 < par.leg/Q) (z : ℝ × ℝ) :
    z ∈ negSet (copyTriangle par Q T) ↔ toUnit par Q z ∈ negSet T := by
  let s := par.leg/Q
  have a : s⁻¹*(z.1-(par.c-par.leg)) < T.c ↔ z.1 < par.c-par.leg+s*T.c := by
    have ps : 0 < s := p
    rw [inv_mul_eq_div,div_lt_iff₀ ps]
    constructor <;> intro h <;> linarith only [h]
  have b : s*(s⁻¹*(z.2-par.v)-T.v) = z.2-(par.v+s*T.v) := by
    rw [mul_sub,← mul_assoc,mul_inv_cancel₀ p.ne',one_mul]
    ring
  have c : s*(T.leg-(T.c-s⁻¹*(z.1-(par.c-par.leg)))) =
      s*T.leg-(par.c-par.leg+s*T.c-z.1) := by
    rw [mul_sub,mul_sub,← mul_assoc,mul_inv_cancel₀ p.ne',one_mul]
    ring
  change z.1 < par.c-par.leg+s*T.c ∧ |z.2-(par.v+s*T.v)| < s*T.leg-(par.c-par.leg+s*T.c-z.1) ↔
    s⁻¹*(z.1-(par.c-par.leg)) < T.c ∧ |s⁻¹*(z.2-par.v)-T.v| < T.leg-(T.c-s⁻¹*(z.1-(par.c-par.leg)))
  rw [← a,← b,← c,abs_mul,abs_of_pos p]
  exact and_congr_right (fun _ => ⟨fun h => lt_of_mul_lt_mul_left h p.le,
    fun h => mul_lt_mul_of_pos_left h p⟩)

lemma parentSet (par : Triangle) {Q : ℝ} (pQ : 0 < Q) (pl : 0 < par.leg)
    (z : ℝ × ℝ) : z ∈ negSet par ↔ toUnit par Q z ∈ container Q := by
  have s : 0 < par.leg/Q := div_pos pl pQ
  have e : copyTriangle par Q ⟨Q,0,Q⟩ = par := by
    cases par
    simp [copyTriangle,div_mul_cancel₀ _ pQ.ne']
  have c : negSet ⟨Q,0,Q⟩ = container Q := by
    ext z
    change z.1 < Q ∧ |z.2-0| < Q-(Q-z.1) ↔ |z.2| < z.1 ∧ z.1 < Q
    simp [and_comm]
  rw [← c,← transformNeg _ _ s,e]

lemma toUnitQMP (par : Triangle) {Q : ℝ} (pQ : 0 < Q) (pl : 0 < par.leg) :
    Measure.QuasiMeasurePreserving (toUnit par Q) area area := by
  have : area.IsAddHaarMeasure := by unfold area; infer_instance
  have nz : (par.leg/Q)⁻¹ ≠ 0 := (inv_pos.mpr (div_pos pl pQ)).ne'
  let z : ℝ × ℝ := (-(par.c-par.leg),-par.v)
  have e : toUnit par Q = (fun x : ℝ × ℝ => (par.leg/Q)⁻¹ • x) ∘ (fun x => z+x) := by
    funext x
    ext <;> simp [toUnit,z,sub_eq_add_neg,add_comm] <;> ring
  rw [e]
  exact (Measure.quasiMeasurePreserving_smul area nz).comp (measurePreserving_add_left area z).quasiMeasurePreserving

def replacePositive {ι κ α : Type} (P : ι → Triangle) (N : κ → Triangle)
    (Q : ℝ) (U : α → Triangle) : ι ⊕ (κ × α) → Triangle
  | .inl i => P i
  | .inr (j,i) => copyTriangle (N j) Q (U i)

def replaceNegative {κ β : Type} (N : κ → Triangle)
    (Q : ℝ) (V : β → Triangle) (i : κ × β) := copyTriangle (N i.1) Q (V i.2)

theorem replaceDissection {ι κ α β : Type} [Countable κ]
    {P : ι → Triangle} {N : κ → Triangle} {U : α → Triangle} {V : β → Triangle} {R Q : ℝ}
    (ds : Dissection P N R) (du : Dissection U V Q) (pQ : 0 < Q) :
    Dissection (replacePositive P N Q U) (replaceNegative N Q V) R := by
  have p (j : κ) : 0 < (N j).leg/Q := div_pos (ds.nl j) pQ
  have ps (j : κ) (i : α) : posSet (copyTriangle (N j) Q (U i)) ⊆ negSet (N j) :=
    fun z hz => (parentSet _ pQ (ds.nl j) z).mpr (du.pSub i ((transformPos _ _ (p j) z).mp hz))
  have ns (j : κ) (i : β) : negSet (copyTriangle (N j) Q (V i)) ⊆ negSet (N j) :=
    fun z hz => (parentSet _ pQ (ds.nl j) z).mpr (du.nSub i ((transformNeg _ _ (p j) z).mp hz))
  constructor
  · intro i
    cases i with
    | inl i => exact ds.pl i
    | inr i => exact mul_pos (p i.1) (du.pl i.2)
  · exact fun ⟨j,i⟩ => mul_pos (p j) (du.nl i)
  · intro i
    cases i with
    | inl i => exact ds.pSub i
    | inr i => exact (ps i.1 i.2).trans (ds.nSub i.1)
  · exact fun ⟨j,i⟩ => (ns j i).trans (ds.nSub j)
  · rintro (i|⟨j,i⟩) (k|⟨l,k⟩) ne
    · exact ds.positiveDisjoint (fun e => ne (congrArg Sum.inl e))
    · exact (ds.cross i l).mono_right (ps l k)
    · exact (ds.cross k j).symm.mono_left (ps j i)
    by_cases e : j=l
    · subst l
      have n : i ≠ k := fun e => ne (by rw [e])
      exact Set.disjoint_left.mpr fun z a b => Set.disjoint_left.mp (du.positiveDisjoint n)
        ((transformPos _ _ (p j) z).mp a) ((transformPos _ _ (p j) z).mp b)
    exact (ds.negativeDisjoint e).mono (ps j i) (ps l k)
  · rintro ⟨j,i⟩ ⟨l,k⟩ ne
    by_cases e : j=l
    · subst l
      have n : i ≠ k := fun e => ne (by rw [e])
      exact Set.disjoint_left.mpr fun z a b => Set.disjoint_left.mp (du.negativeDisjoint n)
        ((transformNeg _ _ (p j) z).mp a) ((transformNeg _ _ (p j) z).mp b)
    exact (ds.negativeDisjoint e).mono (ns j i) (ns l k)
  · rintro (i|⟨j,i⟩) ⟨l,k⟩
    · exact (ds.cross i l).mono_right (ns l k)
    by_cases e : j=l
    · subst l
      exact Set.disjoint_left.mpr fun z a b => Set.disjoint_left.mp (du.cross i k)
        ((transformPos _ _ (p j) z).mp a) ((transformNeg _ _ (p j) z).mp b)
    exact (ds.negativeDisjoint e).mono (ps j i) (ns l k)
  have all := ae_all_iff.mpr (fun j : κ => (toUnitQMP (N j) pQ (ds.nl j)).ae du.cover)
  filter_upwards [ds.cover,all] with z h all hz
  rcases h hz with a|b
  · obtain ⟨i,hi⟩ := Set.mem_iUnion.mp a
    exact Or.inl (Set.mem_iUnion.mpr ⟨Sum.inl i,hi⟩)
  obtain ⟨j,hj⟩ := Set.mem_iUnion.mp b
  rcases all j ((parentSet _ pQ (ds.nl j) z).mp hj) with a|b
  · obtain ⟨i,hi⟩ := Set.mem_iUnion.mp a
    exact Or.inl (Set.mem_iUnion.mpr ⟨Sum.inr (j,i),(transformPos _ _ (p j) z).mpr hi⟩)
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp b
  exact Or.inr (Set.mem_iUnion.mpr ⟨(j,i),(transformNeg _ _ (p j) z).mpr hi⟩)
