import Exact.SectionFamily

/-! Selection of the slope before taking linear combinations or choosing
a rotation level. The numerator alphabet is unrestricted. -/
noncomputable section
namespace ArticleI
open MvPolynomial
open scoped Classical
variable {T : Alphabet} {ι : Type} [Fintype ι]

def extremePair (x y : T) (D : MvPolynomial T K) (u v : ℕ) :=
  0 < u ∧ 0 < v ∧ (∀ a ∈ D.support, v*a y ≤ u*a x) ∧
    ∃ a ∈ D.support, a y = u ∧ a x = v

theorem extremeOfVariable {x y : T} {D : MvPolynomial T K}
    (sec : X x ∣ 1-D) (mem : y ∈ D.vars) : ∃ u v, extremePair x y D u v := by
  obtain ⟨a,ha,hy⟩ := (mem_vars_iff_mem_support _).mp mem
  let s := D.support.filter fun b => b y ≠ 0
  obtain ⟨b,hb,max⟩ := Finset.exists_max_image s (fun c => (c y : ℚ) / (c x : ℚ))
    ⟨a,Finset.mem_filter.mpr ⟨ha,Finsupp.mem_support_iff.mp hy⟩⟩
  have pos (c) (hc : c ∈ s) : 0 < c x := by
    obtain ⟨h,n⟩ := Finset.mem_filter.mp hc
    exact (sectionPositive x sec).2 c h (fun e => n (by rw [e];rfl))
  obtain ⟨bd,bn⟩ := Finset.mem_filter.mp hb
  refine ⟨b y,b x,Nat.pos_of_ne_zero bn,pos b hb,?_,b,bd,rfl,rfl⟩
  intro c hc
  by_cases z : c y = 0
  · simp [z]
  have h : c ∈ s := Finset.mem_filter.mpr ⟨hc,z⟩
  have r := (div_le_div_iff₀ (Nat.cast_pos.mpr (pos c h) : (0:ℚ) < c x)
    (Nat.cast_pos.mpr (pos b hb))).mp (max c h)
  rw [mul_comm (b x)]
  exact_mod_cast r

def positiveSection (p q : ℕ) (f : ι → Series) :=
  ∃ (T : Alphabet) (L : Labels) (x y : T) (D : MvPolynomial T K)
    (N : ι → L → MvPolynomial T K) (u v : ℕ),
    PrimeSet T ∧ x.val = p ∧ y.val = q ∧ D.vars ⊆ {x,y} ∧ X x ∣ 1-D ∧
    extremePair x y D u v ∧ (∀ i, applyOp T D (f i) = expression T L (N i)) ∧
    ∀ B, (∀ i j, D ∣ B*N i j) → D ∣ B

theorem splitSection {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    {f : ι → Series} (hf : ∀ i, SolutionOn {p,q} (f i)) (fix : ∀ i, f i ∈ fixedMod p) :
    (∀ i, SolutionOn {p} (f i)) ∨ positiveSection p q f := by
  let S : Alphabet := {p,q}
  have hs : PrimeSet S := by
    intro t ht
    simp [S] at ht
    rcases ht with rfl | rfl <;> assumption
  let a : S := ⟨p,by simp [S]⟩
  let b : S := ⟨q,by simp [S]⟩
  obtain ⟨T,L,h,P,N,ht,sec,e,least⟩ := sectionFamily hs a hf fix
  let x := includePrime h a
  let y := includePrime h b
  let D := widen h P
  have g : X x ∣ 1-D := by
    simpa only [map_sub,map_one,widen,rename_X,x,D] using map_dvd (widen h) sec
  have sub : D.vars ⊆ {x,y} := by
    intro i hi
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp (vars_rename (includePrime h) P hi)
    have m := j.property
    simp only [S,Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with m|m
    · rw [show j = a from Subtype.ext m];exact Finset.mem_insert_self _ _
    rw [show j = b from Subtype.ext m];exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  by_cases mem : y ∈ D.vars
  · obtain ⟨u,v,z⟩ := extremeOfVariable g mem
    exact Or.inr ⟨T,L,x,y,D,N,u,v,ht,rfl,rfl,sub,g,z,e,least⟩
  have h1 : ({p} : Alphabet) ⊆ T := by
    intro r hr
    rw [Finset.mem_singleton.mp hr]
    exact x.property
  have inj : Function.Injective (includePrime h1) :=
    fun _ _ he => Subtype.ext (congrArg (fun z : T => z.val) he)
  have vs : (D.vars : Set T) ⊆ Set.range (includePrime h1) := by
    intro j hj
    have m := sub hj
    simp only [Finset.mem_insert,Finset.mem_singleton] at m
    exact ⟨⟨p,by simp⟩, (m.resolve_right (fun v => mem (v ▸ hj))).symm⟩
  obtain ⟨Q,d⟩ := exists_rename_eq_of_vars_subset_range D (includePrime h1) inj vs
  change widen h1 Q = D at d
  have nz : Q ≠ 0 := by
    intro z
    have one := (sectionPositive x g).1
    rw [← d,z,map_zero,map_zero] at one
    exact zero_ne_one one
  have h0 : PrimeSet {p} := fun r hr => (Finset.mem_singleton.mp hr).symm ▸ hp
  left
  intro i
  refine ⟨h0,(hf i).2.1,Q,nz,?_⟩
  rw [← widenAction h0 ht h1 Q (hf i).2.1,d,show applyOp T D (f i) = _ from e i]
  exact expressionAllowed ht _
end ArticleI
