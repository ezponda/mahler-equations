import Core.Return162
import Mathlib.FieldTheory.Separable
noncomputable section
namespace II164
open Polynomial
variable {Ω : Type} [Field Ω] [IsAlgClosed Ω] {l : ℕ} [hp : Fact l.Prime] [CharP Ω l]

theorem linearized (a b : Ω) (ha : a ≠ 0) (hb : b ≠ 0) (z : Ω) :
    ∃ S : Finset Ω, S.card = l ∧ ∀ x, x ∈ S ↔ a*x+b*x^l=z := by
  classical
  let p := C a*X+C b*X^l-C z
  have hd : p.natDegree = l := by
    have e : (C a*X+C b*X^l).natDegree = l := by
      rw [natDegree_add_eq_right_of_natDegree_lt]
      · simp [hb]
      simp [ha,hb,hp.out.one_lt]
    rw [show p = _ from rfl,natDegree_sub_eq_left_of_natDegree_lt _]
    · exact e
    simp [e,hp.out.pos]
  have hn : p ≠ 0 := by
    intro h
    exact hp.out.ne_zero (by simpa [h] using hd.symm)
  have hs : p.Separable := by
    rw [separable_def']
    refine ⟨0,C a⁻¹,?_⟩
    have e : derivative p = C a := by
      simp [p,derivative_mul,derivative_X_pow,CharP.cast_eq_zero]
    rw [zero_mul,zero_add,e,← map_mul,inv_mul_cancel₀ ha,map_one]
  refine ⟨p.roots.toFinset,?_,?_⟩
  · rw [Multiset.toFinset_card_of_nodup (nodup_roots hs),
      ← (IsAlgClosed.splits p).natDegree_eq_card_roots,hd]
  intro x
  rw [Multiset.mem_toFinset,mem_roots hn]
  simp [IsRoot,p,sub_eq_zero]
private theorem onto (a b : Ω) (ha : a ≠ 0) (hb : b ≠ 0) (z : Ω) :
    ∃ x, a*x+b*x^l=z := by
  obtain ⟨S,hS,e⟩ := linearized (l:=l) a b ha hb z
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (hS.symm ▸ hp.out.pos : 0 < S.card)
  exact ⟨x,(e x).mp hx⟩

theorem infinite (σ : Ω ≃+* Ω) (a b : Ω) (ha : a ≠ 0) (hb : b ≠ 0) :
    Set.Infinite {x : Ω | ∃ n : ℕ, (fun y => a*σ y+b*(σ y)^l)^[n] x = 0} := by
  classical
  let f (y : Ω) := a*σ y+b*(σ y)^l
  let T := {x : Ω | ∃ n : ℕ, f^[n] x = 0}
  have z : f 0 = 0 := by simp [f,hp.out.ne_zero]
  have back (x : Ω) (h : f x ∈ T) : x ∈ T := by
    obtain ⟨n,hn⟩ := h
    exact ⟨n+1,by rw [Function.iterate_succ_apply,hn]⟩
  let g (x : T) : T := ⟨f x,by
    obtain ⟨n,hn⟩ := x.property
    exact ⟨n,by rw [← Function.iterate_succ_apply,Function.iterate_succ_apply',hn,z]⟩⟩
  have sur : Function.Surjective g := by
    intro x
    obtain ⟨y,hy⟩ := onto (l:=l) a b ha hb x
    have e : f (σ.symm y) = x := by simpa [f] using hy
    exact ⟨⟨σ.symm y,back _ (e.symm ▸ x.property)⟩,Subtype.ext e⟩
  intro fin
  let : Finite T := Set.Finite.to_subtype fin
  have inj := Finite.injective_iff_surjective.mpr sur
  obtain ⟨S,hS,e⟩ := linearized (l:=l) a b ha hb 0
  obtain ⟨x,hx,y,hy,ne⟩ := Finset.one_lt_card.mp (show 1 < S.card by rw [hS]; exact hp.out.one_lt)
  have ex : f (σ.symm x) = 0 := by simpa [f] using (e x).mp hx
  have ey : f (σ.symm y) = 0 := by simpa [f] using (e y).mp hy
  have H (v : Ω) (hv : f v = 0) : v ∈ T := ⟨1,hv⟩
  have E : (⟨σ.symm x,H _ ex⟩ : T) = ⟨σ.symm y,H _ ey⟩ :=
    inj (Subtype.ext (ex.trans ey.symm))
  exact ne (σ.symm.injective (congrArg Subtype.val E))

theorem vector {ι : Type} [Fintype ι] [DecidableEq ι] (M U : Matrix ι ι Ω)
    (inv : IsUnit M) (tw : ∀ i j, (∑ k, M i k * U k j) = (M i j)^l)
    (a b : Ω) (ha : a ≠ 0) (hb : b ≠ 0) (z : ι → Ω) :
    ∃ x : ι → Ω, ∀ i, a*x i + ∑ j, U i j*b*(x j)^l = z i := by
  choose y hy using fun i => onto (l:=l) a b ha hb (M.mulVec z i)
  obtain ⟨x,rfl⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr inv y
  refine ⟨x,?_⟩
  let v (i : ι) := b*(x i)^l
  have H : a • x + U.mulVec v = z := by
    apply Matrix.mulVec_injective_of_isUnit inv
    rw [Matrix.mulVec_add,Matrix.mulVec_smul,Matrix.mulVec_mulVec]
    funext i
    rw [← hy i]
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Matrix.mulVec,dotProduct,
      Matrix.mul_apply,tw,sum_pow_char,mul_pow,Finset.mul_sum,v]
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    ring
  intro i
  simpa [Matrix.mulVec,dotProduct,v,mul_assoc] using congrFun H i
end II164
