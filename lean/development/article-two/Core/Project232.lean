import Core.Local209
noncomputable section
namespace II232
open WittVector MvPolynomial
open scoped Classical
variable {K A I J : Type} [Field K] [CommRing A] [Algebra K A]
    {l : ℕ} [Fact l.Prime] [Fintype J]
abbrev Ix {B : Type} (n : B → ℕ) := Σ b, Fin (n b)
def pack {B R : Type} [CommRing R] (l : ℕ) [Fact l.Prime] (n : B → ℕ)
    (x : Ix n → R) (b : B) :=
  WittVector.mk l fun k => if h : k < n b then x ⟨b,k,h⟩ else 0
def read {B R : Type} [CommRing R] (n : B → ℕ) (u : B → WittVector l R)
    (i : Ix n) := (u i.1).coeff i.2.val
variable (n : I → ℕ) (m : J → ℕ) (c : I → J → WittVector l K)
def project (u : I ⊕ J → WittVector l A) (i : I) :=
  u (.inl i) + ∑ j, WittVector.map (algebraMap K A) (c i j) * u (.inr j)
def big (n : I → ℕ) (m : J → ℕ) : I ⊕ J → ℕ := Sum.elim n m
def pol (i : Ix n) : MvPolynomial (Ix (big n m)) K :=
  read n (project c (pack l (big n m) X)) i

theorem natural (x : Ix (big n m) → A) (i : Ix n) :
    aeval x (pol n m c i) = read n (project c (pack l (big n m) x)) i := by
  let f := (aeval x (R:=K)).toRingHom
  have E (b) : WittVector.map f (pack l (big n m) (X (R:=K)) b) = pack l (big n m) x b := by
    ext k
    by_cases h : k < big n m b <;> simp [pack,f,h]
  have C' (j) : WittVector.map f (WittVector.map (algebraMap K _) (c i.1 j)) =
      WittVector.map (algebraMap K A) (c i.1 j) := by
    ext k
    simp [f]
  unfold pol read
  change f _ = _
  rw [← WittVector.map_coeff]
  simp only [project,map_add,map_sum,map_mul,E,C']

def sectionX (b : Ix (big n m)) : MvPolynomial (Ix n) K :=
  match b with
  | ⟨.inl i,k⟩ => X ⟨i,k⟩
  | ⟨.inr _,_⟩ => 0
theorem retract (i : Ix n) :
    aeval (sectionX n m (K:=K)) (R:=K) (pol n m c i) = X i := by
  rw [natural]
  have Z (j : J) : pack l (big n m) (sectionX n m (K:=K)) (.inr j) = 0 := by
    ext k
    simp [pack,sectionX]
  rcases i with ⟨i,k⟩
  simp only [read,project,Z,mul_zero,Finset.sum_const_zero,add_zero]
  simp [pack,sectionX,big,k.isLt]

theorem descend (u : I ⊕ J → WittVector l A)
    (enough : ∀ i j, c i j ≠ 0 → n i ≤ m j)
    (ai : AlgebraicIndependent K (read (big n m) u)) :
    AlgebraicIndependent K (read n (project c u)) := by
  let x := read (big n m) u
  have same (b) (d : ℕ) (hd : d ≤ big n m b) :
      truncate d (pack l (big n m) x b) = truncate d (u b) := by
    ext i
    simp [pack,x,read,i.isLt.trans_le hd]
  have eq (z : Ix n) : aeval x (pol n m c z) = read n (project c u) z := by
    rw [natural]
    have H : truncate (n z.1) (project c (pack l (big n m) x) z.1) =
        truncate (n z.1) (project c u z.1) := by
      simp only [project,map_add,map_sum,map_mul]
      congr 1
      · exact same _ _ le_rfl
      apply Finset.sum_congr rfl
      intro j _
      by_cases h : c z.1 j = 0
      · simp [h]
      rw [same _ _ (enough _ _ h)]
    simpa only [coeff_truncate,read] using congrArg (fun w : TruncatedWittVector l (n z.1) A => w.coeff z.2) H
  rw [algebraicIndependent_iff]
  have E : (aeval x (R:=K)).comp (aeval (pol n m c)) = aeval (read n (project c u)) := by
    ext z
    simp [eq]
  rw [← E]
  have H : (aeval (sectionX n m (K:=K)) (R:=K)).comp (aeval (pol n m c)) = AlgHom.id K _ := by
    ext1 z
    rw [AlgHom.comp_apply,aeval_X, retract]
    rfl
  intro P van
  have zero : aeval (pol n m c) P = 0 := algebraicIndependent_iff.mp ai _ van
  exact (DFunLike.congr_fun H P).symm.trans (by
    rw [AlgHom.comp_apply,zero,map_zero])
theorem integral [Nontrivial A] {R : Type} [CommRing R] (F : R →+* WittVector l A)
    (u : I ⊕ J → R) (a : I → J → R)
    (matchC : ∀ i j, F (a i j) = WittVector.map (algebraMap K A) (c i j))
    (enough : ∀ i j, a i j ≠ 0 → n i ≤ m j)
    (ai : AlgebraicIndependent K (read (big n m) (F ∘ u))) :
    AlgebraicIndependent K (read n (fun i => F (u (.inl i) + ∑ j, a i j * u (.inr j)))) := by
  have E (i j) (h : c i j ≠ 0) : n i ≤ m j := by
    apply enough
    intro z
    apply h
    apply WittVector.map_injective _ (algebraMap K A).injective
    rw [← matchC,z,map_zero,map_zero]
  simp only [map_add,map_sum,map_mul,matchC]
  exact descend n m c (F ∘ u) E ai
end II232
