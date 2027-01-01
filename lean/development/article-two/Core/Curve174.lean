import Core.Window174
import Core.TwoGcd174
import Core.TwoFourier174
import Core.Deck174
noncomputable section
namespace II174.Orbit
open Polynomial IntermediateField
open scoped IntermediateField.algebraAdjoinAdjoin Classical
variable {C Ω : Type} [Field C] [Field Ω] [Algebra C Ω]

variable [IsAlgClosed C] [IsAlgClosed Ω] {q : ℕ}

theorem generate (x y : Ω) (hx : Transcendental C x)
    [Algebra.IsAlgebraic C⟮x⟯ Ω] (σ : Ω ≃ₐ[C] Ω) (move : σ x = x^q)
    (stable : y ∈ C⟮x,σ y⟯) (hq : 2 ≤ q) (unitq : (q:C) ≠ 0) :
    ∃ (e : ℕ) (u : Ω), 0 < e ∧ u^e = x ∧ C⟮x,y⟯ = C⟮u⟯ := by
  let : Algebra.IsIntegral C⟮x⟯ Ω := Algebra.IsAlgebraic.isIntegral
  let L := C⟮x,y⟯
  have lx : x ∈ L := mem_adjoin_pair_left C x y
  have ly : y ∈ L := mem_adjoin_pair_right C x y
  obtain ⟨a,D,ha,an,b⟩ := clear hx (Algebra.IsAlgebraic.isAlgebraic (R:=C⟮x⟯) y)
  have la : a ∈ L := (adjoin_simple_le_iff.mpr lx) ha
  let N := (mini C⟮x⟯ y).natDegree
  obtain ⟨n,big⟩ := pow_unbounded_of_one_lt (D*N*N) (show 1 < q from hq)
  let Q := q^n
  have qn : (Q:C) ≠ 0 := by rw [show Q = q^n from rfl,Nat.cast_pow]; exact pow_ne_zero n unitq
  obtain ⟨z,hz⟩ := root qn
  obtain ⟨τ,tx,deck⟩ := Deck.deck x y hx σ move stable hq n z hz
  let M := N.factorial
  have mp : 0 < M := Nat.factorial_pos _
  obtain ⟨t,ht⟩ := IsAlgClosed.exists_pow_nat_eq x mp
  have tn : t ≠ 0 := by
    intro e
    rw [e,zero_pow mp.ne'] at ht
    exact hx.ne_zero ht.symm
  have H : t^M ∈ L := by rwa [ht]
  obtain ⟨r,rp,hr,step⟩ := primitive L tn mp H
  obtain ⟨e,he⟩ := step _ H
  have ep : 0 < e := Nat.pos_of_ne_zero (by intro h;rw [h,mul_zero] at he;exact mp.ne' he)
  have power : (t^r)^e = x := by rw [← pow_mul,← he,ht]
  let F := C⟮t^r⟯
  have fx : x ∈ F := power ▸ pow_mem (mem_adjoin_simple_self C (t^r)) e
  have iter (i : ℕ) : (τ^i) (a*y) ∈ L := by
    induction i with
    | zero => rw [pow_zero];exact mul_mem la ly
    | succ i ih => rw [pow_succ'];exact (deck _ ih).2
  have pr (j : ℕ) : proj Q z τ (a*y) j ∈ F := by
    let v := proj Q z τ (a*y) j
    have vl : v ∈ L := sum_mem fun i _ =>
      mul_mem (IntermediateField.algebraMap_mem L _) (iter i)
    have bv : Bounded C x D v := stableSum τ tx (hz.ne_zero (by unfold Q;omega)) b _ Q
    have le : (mini C⟮x⟯ v).natDegree ≤ N := miniLe vl
    have pos : 0 < (mini C⟮x⟯ v).natDegree := by
      simp only [mini,natDegree_map]
      exact minpoly.natDegree_pos (Algebra.IsIntegral.isIntegral v)
    have tv := proj_eigen hz qn τ (a*y) (deck _ (mul_mem la ly)).1 j
    obtain ⟨c,k,h⟩ := eigen hx hz τ tx bv tv big le (Nat.dvd_factorial pos le) ht tn
    change v = _ at h
    change v ∈ F
    rw [h] at vl ⊢
    by_cases cn : c = 0
    · simp [cn]
    have tk : t^k ∈ L := by
      have hh := div_mem vl (IntermediateField.algebraMap_mem L c)
      rwa [mul_div_cancel_left₀ _ ((_root_.map_ne_zero _).mpr cn)] at hh
    obtain ⟨i,rfl⟩ := step k tk
    rw [pow_mul]
    exact mul_mem (IntermediateField.algebraMap_mem F _) (pow_mem (mem_adjoin_simple_self C _) _)

  have sum : ∑ j ∈ Finset.range Q, proj Q z τ (a*y) j ∈ F := sum_mem fun j _ => pr j
  rw [proj_sum hz qn] at sum
  have fa : a ∈ F := (adjoin_simple_le_iff.mpr fx) ha
  have fy := div_mem (div_mem sum (IntermediateField.algebraMap_mem F (Q:C))) fa
  rw [mul_div_cancel_left₀ _ ((_root_.map_ne_zero _).mpr qn),mul_div_cancel_left₀ _ an] at fy
  refine ⟨e,t^r,ep,power,le_antisymm (adjoin_le_iff.mpr ?_) (adjoin_simple_le_iff.mpr hr)⟩
  rintro u (rfl|hu)
  · exact fx
  · rw [Set.mem_singleton_iff.mp hu];exact fy

theorem curve (x y : Ω) (hx : Transcendental C x)
    [Algebra.IsAlgebraic C⟮x⟯ Ω] (σ : Ω ≃ₐ[C] Ω) (move : σ x = x^q)
    (stable : y ∈ C⟮x,σ y⟯) (hq : 2 ≤ q) (unitq : (q:C) ≠ 0) :
    ∃ (e : ℕ) (ξ : C) (t : Ω), 0 < e ∧ Nat.Coprime e q ∧ t^e = x ∧
      σ t = algebraMap C Ω ξ*t^q ∧ ξ^e = 1 ∧ C⟮x,y⟯ = C⟮t⟯ := by
  obtain ⟨e,t,ep,ht,gen⟩ := generate x y hx σ move stable hq unitq
  obtain ⟨cop,ξ,h,hξ⟩ := finalGcd x y t hx σ move stable hq ep ht gen
  exact ⟨e,ξ,t,ep,cop,ht,h,hξ,gen⟩
end II174.Orbit
