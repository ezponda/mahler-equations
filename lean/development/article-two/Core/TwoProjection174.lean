import Core.Two174
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra

noncomputable section
namespace II174
open Polynomial
variable {C Ω : Type} [Field C] [Field Ω] {e : ℕ} {ρ τ : RatFunc C →+* Ω}

-- Terms supported off the zero residue class in the exponent of t.
inductive Off (ρ : RatFunc C →+* Ω) (t : Ω) (e : ℕ) : Ω → Prop
  | zero : Off ρ t e 0
  | add {x y} : Off ρ t e x → Off ρ t e y → Off ρ t e (x + y)
  | term (r : RatFunc C) (i : ℕ) (h : ¬ e ∣ i) : Off ρ t e (ρ r * t^i)

variable {t x : Ω}
theorem Off.scale (h : Off ρ t e x) (r : RatFunc C) : Off ρ t e (ρ r * x) := by
  induction h with
  | zero => rw [mul_zero]; exact .zero
  | add _ _ p q => rw [mul_add]; exact .add p q
  | term s i hi => rw [← mul_assoc,← map_mul]; exact .term _ _ hi

theorem Off.transform (h : Off ρ t e x) (σ : Ω ≃+* Ω) (q : ℕ)
    (cop : Nat.Coprime e q) (stable : ∀ r, ∃ s, σ (ρ r) = ρ s)
    (ξ : RatFunc C) (move : σ t = ρ ξ * t^q) : Off ρ t e (σ x) := by
  induction h with
  | zero => rw [map_zero]; exact .zero
  | add _ _ p r => rw [map_add]; exact .add p r
  | term s i hi =>
    obtain ⟨r,hr⟩ := stable s
    rw [map_mul,map_pow,hr,move,mul_pow,← pow_mul,← mul_assoc,← map_pow,← map_mul]
    exact .term _ _ (fun h => hi (cop.dvd_of_dvd_mul_left h))

structure Ramified (ρ τ : RatFunc C →+* Ω) (e : ℕ) : Prop where
  pos : 0 < e
  con : ∀ c, ρ (RatFunc.C c) = τ (RatFunc.C c)
  ind : (τ RatFunc.X)^e = ρ RatFunc.X

namespace Ramified
theorem expand_eq (h : Ramified ρ τ e) (P : Polynomial C) :
    τ (II106.rf (Polynomial.expand C e P)) = ρ (II106.rf P) := by
  unfold II106.rf
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add,hp,hq]
  | monomial n c =>
    rw [← C_mul_X_pow_eq_monomial]
    simp only [map_mul,map_pow,expand_C,expand_X,RatFunc.algebraMap_C,RatFunc.algebraMap_X,h.ind,h.con]

theorem represent (h : Ramified ρ τ e) (x : Ω) (hx : x ∈ Set.range τ) :
    ∃ r : RatFunc C, Off ρ (τ RatFunc.X) e (x - ρ r) := by
  let : Algebra (RatFunc C) Ω := ρ.toAlgebra
  let t := τ RatFunc.X
  have alg : IsAlgebraic (RatFunc C) t := by
    refine ⟨X^e - Polynomial.C RatFunc.X,?_,?_⟩
    · intro he
      have E := congrArg natDegree (sub_eq_zero.mp he)
      rw [natDegree_X_pow,natDegree_C] at E
      exact h.pos.ne' E
    · rw [map_sub,map_pow,aeval_X,aeval_C]
      exact sub_eq_zero.mpr h.ind
  let L := IntermediateField.adjoin (RatFunc C) ({t} : Set Ω)
  have incl (P : Polynomial C) : τ (II106.rf P) ∈ L := by
    unfold II106.rf
    induction P using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add,map_add];exact L.add_mem hp hq
    | monomial n c =>
      rw [← C_mul_X_pow_eq_monomial,map_mul,map_mul,map_pow,map_pow,RatFunc.algebraMap_C,
        RatFunc.algebraMap_X,← h.con]
      exact L.mul_mem (L.algebraMap_mem _) (pow_mem (IntermediateField.mem_adjoin_simple_self _ _) n)
  have mem : x ∈ L.toSubalgebra := by
    obtain ⟨f,rfl⟩ := hx
    rw [← RatFunc.num_div_denom f,map_div₀]
    exact L.div_mem (incl _) (incl _)
  unfold L at mem
  rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic alg] at mem
  obtain ⟨P,rfl⟩ := Algebra.adjoin_mem_exists_aeval _ _ mem
  clear hx mem
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨a,ha⟩ := hp
    obtain ⟨b,hb⟩ := hq
    exact ⟨a+b,by rw [map_add,map_add,add_sub_add_comm];exact .add ha hb⟩
  | monomial n c =>
    rw [← C_mul_X_pow_eq_monomial,map_mul,map_pow,aeval_X,aeval_C]
    change ∃ r, Off ρ t e (ρ c * t^n - ρ r)
    by_cases hn : e ∣ n
    · obtain ⟨k,rfl⟩ := hn
      refine ⟨c * RatFunc.X^k,?_⟩
      rw [pow_mul,show t^e = _ from h.ind,map_mul,map_pow,sub_self]
      exact .zero
    · exact ⟨0,by rw [map_zero,sub_zero]; exact .term _ _ hn⟩

private theorem gap_mul {P : Polynomial C} (gap : ∀ i, P.coeff (e*i) = 0)
    (Q : Polynomial C) : ∀ i, (P * Polynomial.expand C e Q).coeff (e*i) = 0 := by
  induction Q using Polynomial.induction_on' with
  | add p q hp hq => intro i;rw [map_add,mul_add,coeff_add,hp,hq,add_zero]
  | monomial n c =>
    intro i
    rw [← C_mul_X_pow_eq_monomial,map_mul (Polynomial.expand C e),map_pow (Polynomial.expand C e),expand_C,expand_X,← pow_mul,
      ← mul_assoc,coeff_mul_X_pow']
    split
    · rw [← Nat.mul_sub,coeff_mul_C,gap,zero_mul]
    · rfl

private theorem clear (h : Ramified ρ τ e) (off : Off ρ (τ RatFunc.X) e x) :
    ∃ D P : Polynomial C, D ≠ 0 ∧ (∀ i, P.coeff (e*i) = 0) ∧
        x * ρ (II106.rf D) = τ (II106.rf P) := by
  induction off with
  | zero => exact ⟨1,0,one_ne_zero,by simp,by simp [II106.rf]⟩
  | add hx hy xh yh =>
    obtain ⟨d,p,hd,hp,ep⟩ := xh
    obtain ⟨b,r,hb,hr,er⟩ := yh
    refine ⟨d*b,p * Polynomial.expand C e b + r * Polynomial.expand C e d,mul_ne_zero hd hb,
      fun i => by rw [coeff_add,gap_mul hp,gap_mul hr,add_zero],?_⟩
    have H (a b : Polynomial C) : II106.rf (a*b) = II106.rf a * II106.rf b := map_mul _ _ _
    have A (a b : Polynomial C) : II106.rf (a+b) = II106.rf a + II106.rf b := map_add _ _ _
    rw [A,H,H,H,map_mul,map_add,map_mul,map_mul,h.expand_eq,h.expand_eq,← ep,← er]
    ring
  | term r i hi =>
    refine ⟨r.denom,Polynomial.expand C e r.num * X^i,RatFunc.denom_ne_zero r,?_,?_⟩
    · intro n
      rw [coeff_mul_X_pow']
      split
      · next le =>
        rw [Polynomial.coeff_expand h.pos,ite_eq_right]
        intro hd
        exact hi ((Nat.dvd_sub_iff_right le (dvd_mul_right e n)).mp hd)
      · rfl
    · have hnum : r * II106.rf r.denom = II106.rf r.num :=
        (div_eq_iff (RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero r))).mp
          (RatFunc.num_div_denom r) |>.symm
      rw [mul_right_comm,← map_mul,hnum,← h.expand_eq r.num]
      simp only [II106.rf,map_mul,map_pow,RatFunc.algebraMap_X]

theorem disjoint (h : Ramified ρ τ e) (r : RatFunc C) (off : Off ρ (τ RatFunc.X) e (ρ r)) :
    r = 0 := by
  obtain ⟨D,P,hd,gap,eq⟩ := h.clear off
  have E : ρ r * ρ (II106.rf D) * ρ (II106.rf r.denom) =
      ρ (II106.rf (r.num * D)) := by
    have hnum : r * II106.rf r.denom = II106.rf r.num :=
        (div_eq_iff (RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero r))).mp
          (RatFunc.num_div_denom r) |>.symm
    rw [mul_right_comm,← map_mul,hnum]
    simp only [II106.rf,map_mul]
  rw [eq,← h.expand_eq,← h.expand_eq] at E
  have E' : P * Polynomial.expand C e r.denom = Polynomial.expand C e (r.num * D) := by
    apply IsFractionRing.injective (Polynomial C) (RatFunc C)
    apply τ.injective
    rw [map_mul,map_mul]
    exact E
  have nz : r.num * D = 0 := by
    ext i
    rw [coeff_zero,← Polynomial.coeff_expand_mul' h.pos,← E']
    exact gap_mul gap _ i
  exact RatFunc.num_eq_zero_iff.mp ((mul_eq_zero.mp nz).resolve_right hd)

end Ramified
end II174
