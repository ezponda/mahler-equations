import ArticleOne.I4ContactoPositive
import Exact.Sections
open ArticleI Polynomial
namespace I4Contacto
noncomputable section
variable {p n : ℕ} {S : Alphabet} {f : Series}

lemma omittedSeed (hp : p.Prime) (sol : SolutionOn S f) (fix : f ∈ fixedMod p) (n : ℕ) :
    omitMultiples (p^n) f ∈ seedSpace := by
  apply rationalInFamily (S := S) _ (fixedResidual hp fix n)
  exact (familyIff sol.1 _).mp ((family sol.1).sub_mem
    ((familyIff sol.1 _).mpr sol) (meanFamily hp sol n))

def lower (p n : ℕ) := seedSpan (fun d _ => ¬ p^n ∣ d)
lemma splitSeed (hp : p.Prime) (n : ℕ) (h : f ∈ seedSpace) :
    ∃ u ∈ lower p n, ∃ v ∈ seedSpace, f = u + V (p^n) v := by
  have pn := pow_ne_zero n hp.ne_zero
  induction h using Submodule.span_induction with
  | mem f h =>
    obtain ⟨d,hd,a,rfl⟩ := h
    by_cases div : p^n ∣ d
    · obtain ⟨e,rfl⟩ := div
      have he := Nat.pos_of_mul_pos_left hd
      exact ⟨0,Submodule.zero_mem _,_,dilateMem he (seedMem a),by
        rw [zero_add,Vcompose pn he.ne']⟩
    · exact ⟨_,Submodule.subset_span ⟨d,hd,a,div,rfl⟩,0,Submodule.zero_mem _,by simp [Vexpand pn,basisSeed]⟩
  | zero => exact ⟨0,Submodule.zero_mem _,0,Submodule.zero_mem _,by simp [Vexpand pn]⟩
  | add x y _ _ hx hy =>
    obtain ⟨u,hu,v,hv,rfl⟩ := hx
    obtain ⟨a,ha,b,hb,rfl⟩ := hy
    refine ⟨_,Submodule.add_mem _ hu ha,_,seedSpace.add_mem hv hb,?_⟩
    rw [Vexpand pn,Vexpand pn,Vexpand pn,map_add,add_add_add_comm]
  | smul a x _ hx =>
    obtain ⟨u,hu,v,hv,rfl⟩ := hx
    refine ⟨_,Submodule.smul_mem _ a hu,_,seedSpace.smul_mem a hv,?_⟩
    rw [Vexpand pn,Vexpand pn,map_smul,smul_add]

theorem truncateFixed (hp : p.Prime) (sol : SolutionOn S f) (fix : f ∈ fixedMod p) (n : ℕ) :
    ∃ u ∈ lower p n, (∃ v, f = u + V (p^n) v) ∧
      ∀ g : Rot p, g^(p^n) = 1 → increment f g = increment u g := by
  obtain ⟨u,hu,v,_,eq⟩ := splitSeed hp n (omittedSeed hp sol fix n)
  have e : f = u + V (p^n) (v + down (p^n) f) := by
    rw [omitMultiples,sub_eq_iff_eq_add] at eq
    rw [Vexpand (pow_ne_zero n hp.ne_zero),map_add,← Vexpand,← Vexpand,← add_assoc]
    exact eq
  refine ⟨u,hu,⟨_,e⟩,?_⟩
  intro g h
  conv_lhs => rw [e]
  rw [increment,map_add,rotateDilate g (pow_pos hp.pos _),h,rotateOne,add_sub_add_right_eq_sub,
    increment]
