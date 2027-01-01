import Exact.Moving

/-! Independent rotations from the absence of simultaneous eigenvectors.
The chosen rotations depend only on the space and number of copies. -/
noncomputable section
namespace ArticleI
variable {G V : Type} [CommGroup G] [AddCommGroup V] [Module K V]

def NoEigenvector (ρ : G →* Module.End K V) :=
  ∀ (χ : G →* K) (x : V), (∀ g, ρ g x = χ g • x) → x = 0

theorem finiteStableZero (ρ : G →* Module.End K V) (per : periodicAction G)
    (none : NoEigenvector ρ) (n : ℕ) :
    ∀ (U : Submodule K V) [FiniteDimensional K U],
    Module.finrank K U ≤ n → stableUnder ρ U → ∀ x ∈ U, x = 0 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro U _ dim stable x hx
    by_contra ne
    obtain ⟨l,χ,u,e⟩ := eigenform ρ per ne
    let W := U ⊓ l.ker
    have lt : W < U := by
      refine ⟨inf_le_left,fun back => ?_⟩
      have g := LinearMap.mem_ker.mp (Submodule.mem_inf.mp (back hx)).2
      exact one_ne_zero (u.symm.trans g)
    have st : stableUnder ρ W := by
      intro g y hy
      obtain ⟨a,b⟩ := Submodule.mem_inf.mp hy
      refine ⟨stable g y a,LinearMap.mem_ker.mpr ?_⟩
      rw [e,LinearMap.mem_ker.mp b,mul_zero]
    have : FiniteDimensional K W := Submodule.finiteDimensional_of_le lt.le
    have low := (Submodule.finrank_lt_finrank_of_lt lt).trans_le dim
    apply ne
    apply none χ
    intro g
    apply sub_eq_zero.mp
    apply ih _ low W le_rfl st
    refine ⟨U.sub_mem (stable g x hx) (U.smul_mem _ hx),LinearMap.mem_ker.mpr ?_⟩
    rw [map_sub,map_smul,e,smul_eq_mul,sub_self]

theorem escapesOfNoEigenvector (ρ : G →* Module.End K V) (per : periodicAction G)
    (none : NoEigenvector ρ) : Escapes ρ := by
  intro U _ x hx
  let S := Set.range (fun g => ρ g x)
  let W := Submodule.span K S
  have sub : W ≤ U := Submodule.span_le.mpr (by rintro _ ⟨g,rfl⟩; exact hx g)
  have : FiniteDimensional K W := Submodule.finiteDimensional_of_le sub
  have st : stableUnder ρ W := by
    intro g
    have h : W.map (ρ g) ≤ W := by
      rw [show W = Submodule.span K S from rfl,Submodule.map_span]
      apply Submodule.span_mono
      rintro _ ⟨_,⟨t,rfl⟩,rfl⟩
      exact ⟨g*t,by dsimp; rw [map_mul,Module.End.mul_apply]⟩
    exact fun y hy => h ⟨y,hy,rfl⟩
  exact finiteStableZero ρ per none _ W le_rfl st x
    (Submodule.subset_span (show x ∈ S from ⟨1,by simp⟩))

theorem avoidSpace (ρ : G →* Module.End K V) (per : periodicAction G)
    (U W : Submodule K V) (esc : EscapesOn ρ U) [FiniteDimensional K U] [FiniteDimensional K W] :
    ∃ g, ∀ x ∈ U, ρ g x ∈ W → x = 0 := by
  let a := U.subtype.comp (LinearMap.fst K U W)
  let b := W.subtype.comp (LinearMap.snd K U W)
  have inj (g : G) (_ : (1:K) ≠ 0) (z : U × W) (u : a z = 0) (v : b z = 0) : z = 0 :=
    Prod.ext (Subtype.ext u) (Subtype.ext v)
  obtain ⟨g,_,k⟩ := movingInjective ρ per esc W _ (U × W)
    le_rfl (fun _ => a) (fun _ => b) (fun _ => fixedMode _) (fun _ => fixedMode _)
    (fun _ z => z.1.property) (fun _ z => z.2.property) (fun _ => 1) (fixedMode 1) ⟨1,one_ne_zero⟩ inj
  refine ⟨g,?_⟩
  intro x hx h
  let z : U × W := (⟨x,hx⟩,⟨-ρ g x,W.neg_mem h⟩)
  have e := k z (show ρ g x + -ρ g x = 0 from add_neg_cancel _)
  exact congrArg (fun y : U × W => y.1.val) e

theorem independentCopies (ρ : G →* Module.End K V) (per : periodicAction G)
    (U : Submodule K V) (esc : EscapesOn ρ U) [FiniteDimensional K U] (k : ℕ) :
    ∃ gs : Fin (k+1) → G, (∃ i, gs i = 1) ∧
      ∀ v : Fin (k+1) → U, (∑ i, ρ (gs i) (v i).val) = 0 → ∀ i, v i = 0 := by
  induction k with
  | zero =>
    refine ⟨fun _ => 1,⟨0,rfl⟩,?_⟩
    intro v h i
    simpa [show i = 0 by omega] using h
  | succ k ih =>
    obtain ⟨gs,⟨j,hj⟩,prev⟩ := ih
    let W := ⨆ i : Fin (k+1), U.map (ρ (gs i))
    obtain ⟨g,hg⟩ := avoidSpace ρ per U W esc
    refine ⟨Fin.cons g gs,⟨j.succ,by simpa using hj⟩,?_⟩
    intro v e
    rw [Fin.sum_univ_succ] at e
    simp only [Fin.cons_zero,Fin.cons_succ] at e
    have f : ∑ i : Fin (k+1), ρ (gs i) (v i.succ).val ∈ W := by
      apply Submodule.sum_mem
      intro i _
      exact (le_iSup (fun i => U.map (ρ (gs i))) i) (Submodule.mem_map.mpr
        ⟨_,(v i.succ).property,rfl⟩)
    have z := hg _ (v 0).property (by rw [eq_neg_of_add_eq_zero_left e];exact W.neg_mem f)
    rw [z,map_zero,zero_add] at e
    exact Fin.cases (Subtype.ext z) (prev (fun i => v i.succ) e)
end ArticleI
