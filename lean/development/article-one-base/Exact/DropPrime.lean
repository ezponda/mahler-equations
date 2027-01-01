import Exact.Increment

/-! Section 7.1. All p-power increments satisfy scalar equations on
the smaller alphabet. The right sides can have arbitrary conductors. -/
noncomputable section
namespace ArticleI
open Finset
open scoped Classical
variable {p : ℕ} {S : Alphabet}

theorem dropPrime (hp : p.Prime) {f : Series} (hf : SolutionOn S f)
    (g : Rot p) : SolutionOn (S.erase p) (increment f g) := by
  have hs := hf.1
  let ht := smallerAlphabet hs p
  obtain ⟨_,P,u,h⟩ := (familyIff hs f).mpr hf
  suffices ∀ n : ℕ, ∀ v : Rot p, v^(p^n) = 1 → increment f v ∈ family ht by
    obtain ⟨n,e⟩ := g.property
    exact (familyIff ht _).mp (this n g (Subtype.ext e))
  intro n
  induction n with
  | zero =>
    intro v hv
    rw [pow_zero,pow_one] at hv
    simp [increment,hv,rotateOne]
  | succ n ih =>
    intro v hv
    let s := (range (p^(n+1))).image (fun j => v^j)
    have mem (j : ℕ) : v^j ∈ s := mem_image.mpr
      ⟨j%(p^(n+1)),mem_range.mpr (Nat.mod_lt j (pow_pos hp.pos _)),
        pow_eq_pow_of_modEq (Nat.mod_modEq j _) hv⟩
    have closed : ∀ t ∈ s, ∀ d : ℕ, t^d ∈ s := by
      intro t e d
      obtain ⟨j,_,rfl⟩ := mem_image.mp e
      rw [← pow_mul]
      exact mem _
    have lower : ∀ t ∈ s, ∀ d : ℕ, p ∣ d → increment f (t^d) ∈ family ht := by
      rintro t e _ ⟨a,rfl⟩
      obtain ⟨j,_,rfl⟩ := mem_image.mp e
      apply ih
      rw [← pow_mul,← pow_mul,show j*((p*a)*p^n) = p^(n+1)*(j*a) by rw [pow_succ];ac_rfl,
        pow_mul,hv,one_pow]
    exact incrementSystem hp hs P u h s closed lower v (by simpa using mem 1)

theorem rotatedSolution (hp : p.Prime) {f : Series} (hf : SolutionOn S f) (g : Rot p) :
    SolutionOn S (rotate g f) := by
  have hs := hf.1
  obtain ⟨_,z,P,nz,r⟩ := dropPrime hp hf g
  let h : S.erase p ⊆ S := erase_subset _ _
  have sub : SolutionOn S (increment f g) :=
    ⟨hs,z,widen h P,widenNe h nz,by rw [widenAction (smallerAlphabet hs p) hs h P z];exact r⟩
  apply (familyIff hs _).mp
  have e := (family hs).add_mem ((familyIff hs _).mpr sub) ((familyIff hs _).mpr hf)
  rwa [increment,sub_add_cancel] at e
end ArticleI
