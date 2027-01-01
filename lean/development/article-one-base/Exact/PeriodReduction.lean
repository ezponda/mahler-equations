import Exact.PeriodSupport

/-! The two-prime contact theorem from support bounds for finite primitive
prefixes. The hypotheses do not mention rotations, rows or test polynomials. -/
noncomputable section
namespace ArticleI
open Submodule
variable {Y I : Type} [Fintype I] {y : Y → Series} {x : I → Series} {p q : ℕ}

def resonantRemainder (d : ℕ) (f u : Y → Series) := ∀ i, ∃ v, f i = u i + V d v

def covered (d h : ℕ) (u : Y → Series) :=
  ∃ t k : ℕ, 0 < t ∧ d ∣ t ∧ t*(k+1) ≤ h ∧ ∀ i, u i ∈ periodTerms t k h 0

def periodSample (p : ℕ) (y : Y → Series) (x : I → Series) :=
  ∃ b c : ℕ, 2 ≤ b ∧ 0 < c ∧ ∀ A : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∃ (l s : ℕ) (u : Y → Series) (v : I → Series), A*s ≤ b^n ∧
      resonantRemainder (p^l) y u ∧ resonantRemainder (p^l) x v ∧
      covered (p^l) s u ∧ covered (p^l) (c*b^n) v ∧
      ∃ t k h m : ℕ, 0 < t ∧ p^l ∣ t ∧ m ∣ t ∧ t*(k+1) ≤ h ∧ b^n/c < m ∧
        (∀ i, v i ∈ periodTerms t k h m) ∧
        ∀ w : I → K, (∃ i, w i ≠ 0) →
          largeLabel (p^l) (h+b^n/c) (∑ i, w i • v i)

theorem prefixIncrement {d : ℕ} (hd : 0 < d) {g : Rot p}
    (prim : IsPrimitiveRoot (rootVal p g) d) {u : Y → Series} (e : resonantRemainder d y u) :
    (fun i => increment (y i) g) = fun i => increment (u i) g := by
  have one : g^d = 1 := Subtype.ext (Units.ext (by
    change ((g.val^d : Kˣ) : K) = 1
    rw [Units.val_pow_eq_pow_val]
    exact prim.pow_eq_one))
  funext i
  obtain ⟨v,a⟩ := e i
  rw [a,increment,map_add,rotateDilate g hd,one,rotateOne,add_sub_add_right_eq_sub,increment]

theorem prefixClears {d h : ℕ} (hd : 0 < d) {g : Rot p}
    (prim : IsPrimitiveRoot (rootVal p g) d) {u : Y → Series} (e : resonantRemainder d y u)
    (b : covered d h u) : ∃ D, clearsAt g y h D := by
  obtain ⟨t,k,ht,dv,le,mem⟩ := b
  obtain ⟨nz,deg,cle⟩ := periodClear prim ht dv le mem
  refine ⟨_,nz,deg,fun i => ?_⟩
  rw [show increment (y i) g = _ from congrFun (prefixIncrement hd prim e) i]
  exact cle i

theorem sampleFromPeriod (hp : p.Prime) (a : periodSample p y x) : slopeSample p y x := by
  obtain ⟨b,c,hb,hc,make⟩ := a
  refine ⟨b,c,hb,hc,fun A => ?_⟩
  obtain ⟨N,work⟩ := make A
  refine ⟨N,fun n hn => ?_⟩
  obtain ⟨l,s,u,v,le,eu,ev,cu,cv,t,k,h,m,ht,dv,mt,lh,hm,mem,edge⟩ := work n hn
  obtain ⟨g,prim⟩ := primitiveLevel hp l
  have hd := pow_pos hp.pos l
  obtain ⟨D,a⟩ := prefixClears hd prim eu cu
  obtain ⟨E,z⟩ := prefixClears hd prim ev cv
  refine ⟨g,D,E,s,le,a,z,?_⟩
  rw [prefixIncrement hd prim ev]
  exact periodRow hp prim ht dv mt lh hm mem edge

def periodDecomposition (p q : ℕ) :=
  ∀ (I : Type) [Fintype I] (f : I → Series), (∀ i, SolutionOn {p,q} (f i)) →
    LinearIndependent K (cl ∘ f) → (∀ i, f i ∈ fixedMod p) →
    (∀ i, SolutionOn {p} (f i)) ∨
    ∃ (a r : ℕ) (y : Fin a → Series) (x : Fin (r+1) → Series),
      a < Fintype.card I ∧
      span K (Set.range (Sum.elim y x)) = span K (Set.range f) ∧
      LinearIndependent K (Sum.elim y x) ∧ periodSample p y x

theorem slopesFromPeriod (hp : p.Prime) (a : periodDecomposition p q) :
    slopeDecomposition p q := by
  intro I _ f sol li fix
  rcases a I f sol li fix with single | ⟨i,r,y,x,lt,sp,ind,sample⟩
  · exact Or.inl single
  exact Or.inr ⟨i,r,y,x,lt,sp,ind,sampleFromPeriod hp sample⟩

theorem fixedFromPeriod (hp : p.Prime) (hq : q.Prime) (a : periodDecomposition p q) :
    FixedContact {p,q} p :=
  fixedReduction hp hq (slopesFromPeriod hp a)
end ArticleI
