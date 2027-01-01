import ArticleOne.I4ContactoClearedCell
open ArticleI Finset Real MvPolynomial
open scoped Classical
namespace I4Contacto
noncomputable section
variable {F : Type*} [NormedField F] {I : Type} [Fintype I] {S : Alphabet}
    {f : I → Series} {α : K}

structure Cleared (L : IntermediateField ℚ K) (τ : I → Series) (α : K)
    (H d : ℕ) (Z : ℝ) where
  D : Polynomial K
  P : I → Polynomial K
  eq : ∀ i, (D:Series)*τ i = (P i:Series)
  regular : D.eval α ≠ 0
  Q : ℕ
  pos : 0 < Q
  price : (Q:ℝ) ≤ Z
  columns : ∀ {E : List ℤ} {N : ℕ}, (∀ j ∈ E, 0 ≤ j ∧ j ≤ H) →
    ∀ s : Cells I E N d, ∀ i, IntegralHouse L
      (s.image Q α (fun k => (P k).eval α / D.eval α) (Pi.single i 1)) Z

theorem prepareColumns (hs : PrimeSet S) (φ : K →+* F) (lt : ‖φ α‖ < 1)
    (a : ∀ i, PrefixData S (f i)) :
    ∃ s : Constants, ∀ (L : IntermediateField ℚ K) [NumberField L], (s : Set K) ⊆ L →
      ∃ Z : ℝ, 1 ≤ Z ∧ ∀ d : ℕ, ∃ M₀, ∀ M ≥ M₀, ∀ H, M^2 < H → H ≤ 4^M →
      Nonempty (Cleared L (sectionCut hs a H M) α H d (Z^H)) := by
  obtain ⟨s,C,bd⟩ := commonAtPlace φ hs a lt
  refine ⟨insert α s,?_⟩
  intro L inst sub
  have sm : (s:Set K) ⊆ L := fun i hi => sub (mem_insert_of_mem hi)
  obtain ⟨D,A,p,pa,w⟩ := fieldWeights _ (L:=L) sub
  obtain ⟨x,xe,ix,hx⟩ := w _ _ (Weight.atom α (mem_insert_self _ _))
  rw [pow_one] at ix
  have ax : ScalarHouse L ((D:K)*α) (D*A) := by
    refine ⟨(D:L)*x,?_,ix,?_⟩
    · change L.val ((D:L)*x) = _
      rw [map_mul,map_natCast];exact congrArg _ xe
    intro σ
    rw [map_mul,map_natCast,norm_mul,Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_left (by simpa using hx σ) (by positivity)
  have pd : (1:ℝ) ≤ D := by exact_mod_cast p
  have aa : (D:ℝ) ≤ D*A := by nlinarith
  obtain ⟨B,pb,hh⟩ := prefixHouse (α:=α) (I:=I) sm
  let T := (D:ℝ)*A
  refine ⟨T*(2*B),one_le_mul_of_one_le_of_one_le (pd.trans aa) (by linarith),?_⟩
  intro d
  refine ⟨C*d+d+1,?_⟩
  intro M hm H l u
  have pm : 0 < M := by omega
  obtain ⟨m,c,⟨r⟩⟩ := bd M H pm u
  have room : m*d ≤ H := by
    apply Nat.le_of_mul_le_mul_right _ (pow_pos pm 2)
    calc
      _ = m*M^2*d := by ring
      _ ≤ C*H*d := Nat.mul_le_mul_right _ c
      _ = H*(C*d) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (by nlinarith)
  obtain ⟨q,pq,small,h⟩ := hh r
  have up : T^H*(2*B^m)^d ≤ (T*(2*B))^H := by
    rw [mul_pow T,mul_pow (2:ℝ),mul_pow (2:ℝ),← pow_mul]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (pow_le_pow_right₀ (by norm_num) (by nlinarith : d ≤ H))
      (pow_le_pow_right₀ pb room) (by positivity) (by positivity)) (by unfold T; positivity)
  refine ⟨⟨r.D,r.N,r.equation,r.regular,D^H*q^d,mul_pos (pow_pos p _) (pow_pos pq _),?_,?_⟩⟩
  · push_cast
    exact le_trans (mul_le_mul (pow_le_pow_left₀ (by positivity) aa _)
      (pow_le_pow_left₀ (by positivity) (small.trans (by have := one_le_pow₀ (n:=m) pb; linarith)) _)
      (by positivity) (by positivity)) up
  intro E N ran cells i
  push_cast
  have ch := columnHouse (by positivity) (by positivity) (scalarNat aa) ax (scalarNat small)
    (fun k => (r.N k).eval α / r.D.eval α) h ran cells i
  intro j
  obtain ⟨z,e,iz,hz⟩ := ch j
  exact ⟨z,e,iz,fun σ => (hz σ).trans up⟩
