import ArticleOne.I4ContactoTransferR4
open ArticleI Finset Real
open scoped Classical
namespace I4Contacto
noncomputable section
variable {S : Alphabet} {I : Type} {H M J d : ℕ}

def multipleSet (S : Alphabet) (H M J : ℕ) (allow : ℕ → Prop) : Set ℕ :=
  {n | 0 < n ∧ n ≤ J*H ∧ ∃ t, Smooth S t ∧ allow t ∧ H ≤ t*M^(Fintype.card S+2) ∧ t ∣ n}

def sumsAtMost (A : Set ℕ) : ℕ → Set ℕ
  | 0 => {0}
  | d+1 => sumsAtMost A d ∪ {n | ∃ a ∈ sumsAtMost A d, ∃ b ∈ A, n = a+b}

def shifted (E : List ℤ) (A : Set ℕ) (d : ℕ) : Set ℕ :=
  {n | ∃ j : ℕ, (j:ℤ) ∈ E ∧ ∃ b ∈ sumsAtMost A d, n = j+b}

lemma zeroSum (A : Set ℕ) (d : ℕ) : 0 ∈ sumsAtMost A d := by
  induction d with
  | zero => exact Set.mem_singleton _
  | succ d ih => exact Or.inl ih

def shiftsOfSupport {f τ : I → Series} {E : List ℤ} {A : Set ℕ}
    (supp : ∀ i n, n ≤ J*H → PowerSeries.coeff n (f i-τ i) ≠ 0 → n ∈ A)
    (sep : ∀ a ∈ shifted E A d, ∀ b ∈ shifted E A d, a < b → a+M^2 < b) :
    Shifts f τ E d (J*H) (M^2) where
  T := shifted E A
  start l j mem := ⟨j,mem,0,zeroSum A l,(add_zero _).symm⟩
  step := by
    rintro l a b i ⟨j,hj,t,ht,rfl⟩ le nz
    exact ⟨j,hj,t+b,Or.inr ⟨t,ht,b,supp i b (by omega) nz,rfl⟩,add_assoc _ _ _⟩
  sep := sep

def denseShifts (hs : PrimeSet S) {f : I → Series} (sol : ∀ i, SolutionOn S (f i))
    (a : ∀ i, PrefixData S (f i)) {E : List ℤ} (pm : 0 < M)
    (sep : let T := shifted E (multipleSet S H M J (fun _ => True)) d
           ∀ i ∈ T, ∀ j ∈ T, i < j → i+M^2 < j) :
    Shifts f (sectionCut hs a H M) E d (J*H) (M^2) := by
  apply shiftsOfSupport _ sep
  intro i n hn nz
  obtain ⟨pos,t,sm,l,dv⟩ := prefixTail hs (sol i).2.1 (a i).Q (a i).U (a i).inv H
    (pow_pos pm (Fintype.card S+2)) n nz
  exact ⟨pos,hn,t,sm,trivial,l,dv⟩
