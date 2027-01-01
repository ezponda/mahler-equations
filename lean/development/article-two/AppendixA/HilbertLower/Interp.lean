import AppendixA.HilbertLower.Koszul
import AppendixA.HilbertLower.Bezout

/-!
# Interpolation in degree `n(b−1)` at isolated points (mult.tex 310–354)

Over an algebraically closed field `F`, let `P : Fin n → F[Y]` have degrees `≤ b` and lie in an ideal
`I`. Suppose that at every zero `a` of `I` some `s` with `s(a) ≠ 0` and some `N ≥ 1` give
`s·(Yᵢ − aᵢ)^N ∈ (P)` for all `i`. Then every polynomial is congruent modulo `I` to one of degree
`≤ n(b−1)`.

The printed proof separates the points of a reduced fibre. Here the functional is applied to the whole
local algebra of `(P)`, and the ideal `Γ` below does the separation: no reducedness is needed.
-/

namespace A186

open MvPolynomial Matrix

noncomputable section

variable {F : Type*} [Field F] {n : ℕ}

local notation "Pn" => MvPolynomial (Fin n) F
local notation "Bi" => MvPolynomial (Fin n ⊕ Fin n) F
local notation "Qq" => MvPolynomial (Fin n) (MvPolynomial (Fin n) F)

/-- Degrees do not grow under an algebra map sending variables to degree `≤ 1`. -/
lemma totalDegree_algHom_le {R : Type*} [CommRing R] {S : Type*} [CommRing S] [Algebra R S]
    {σ τ : Type*} (φ : MvPolynomial σ R →ₐ[R] MvPolynomial τ S)
    (h : ∀ v, (φ (X v)).totalDegree ≤ 1) (p : MvPolynomial σ R) :
    (φ p).totalDegree ≤ p.totalDegree := by
  classical
  conv_lhs => rw [p.as_sum]
  rw [map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm => ?_)
  rw [monomial_eq, map_mul, ← algebraMap_eq, AlgHom.commutes, Finsupp.prod, map_prod]
  refine (totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.algebraMap_apply, totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans ?_
  refine le_trans ?_ (le_totalDegree hm)
  rw [Finsupp.sum]
  refine Finset.sum_le_sum fun v _ => ?_
  rw [map_pow]
  refine (totalDegree_pow _ _).trans ?_
  have := h v
  calc m v * (φ (X v)).totalDegree ≤ m v * 1 := Nat.mul_le_mul_left _ this
    _ = m v := mul_one _

/-- Apply a functional to the coefficients of a polynomial over `F[Y]`. -/
def Lq (ℓ : Pn →ₗ[F] F) (q : Qq) : Pn :=
  AddMonoidAlgebra.ofCoeff (Finsupp.mapRange ℓ (map_zero ℓ) (AddMonoidAlgebra.coeff q))

lemma coeff_Lq (ℓ : Pn →ₗ[F] F) (q : Qq) (m : Fin n →₀ ℕ) : (Lq ℓ q).coeff m = ℓ (q.coeff m) :=
  rfl

lemma Lq_add (ℓ : Pn →ₗ[F] F) (q₁ q₂ : Qq) : Lq ℓ (q₁ + q₂) = Lq ℓ q₁ + Lq ℓ q₂ := by
  ext m; simp [coeff_Lq]

lemma Lq_sub (ℓ : Pn →ₗ[F] F) (q₁ q₂ : Qq) : Lq ℓ (q₁ - q₂) = Lq ℓ q₁ - Lq ℓ q₂ := by
  ext m; simp [coeff_Lq]

lemma Lq_sum {ι : Type*} (ℓ : Pn →ₗ[F] F) (s : Finset ι) (q : ι → Qq) :
    Lq ℓ (∑ i ∈ s, q i) = ∑ i ∈ s, Lq ℓ (q i) := by
  ext m; simp [coeff_Lq, coeff_sum]

lemma Lq_ladd (ℓ₁ ℓ₂ : Pn →ₗ[F] F) (q : Qq) : Lq (ℓ₁ + ℓ₂) q = Lq ℓ₁ q + Lq ℓ₂ q := by
  ext m; simp [coeff_Lq]

lemma Lq_lsmul (c : F) (ℓ : Pn →ₗ[F] F) (q : Qq) : Lq (c • ℓ) q = c • Lq ℓ q := by
  ext m; simp [coeff_Lq]

lemma Lq_lzero (q : Qq) : Lq (0 : Pn →ₗ[F] F) q = 0 := by
  ext m; simp [coeff_Lq]

lemma Lq_map_mul (ℓ : Pn →ₗ[F] F) (c : Pn) (q : Qq) : Lq ℓ (map C c * q) = c * Lq ℓ q := by
  ext m
  rw [coeff_Lq, coeff_mul, coeff_mul, map_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [coeff_map, C_mul', map_smul, smul_eq_mul, coeff_Lq]

lemma Lq_C_mul (ℓ : Pn →ₗ[F] F) (h : Pn) (q : Qq) :
    Lq ℓ (C h * q) = Lq (ℓ ∘ₗ LinearMap.mulLeft F h) q := by
  ext m
  rw [coeff_Lq, coeff_Lq, coeff_C_mul]
  rfl

lemma eval_Lq (ℓ : Pn →ₗ[F] F) (a : Fin n → F) (q : Qq) :
    eval a (Lq ℓ q) = ℓ (eval (fun i => C (a i)) q) := by
  induction q using MvPolynomial.induction_on with
  | C r =>
    have : Lq ℓ (C r) = C (ℓ r) := by
      ext m
      rw [coeff_Lq, coeff_C, coeff_C]
      split_ifs <;> simp
    rw [this, eval_C, eval_C]
  | add p q hp hq => rw [Lq_add, map_add, hp, hq, map_add, map_add]
  | mul_X p i hp =>
    have : Lq ℓ (p * X i) = Lq ℓ p * X i := by
      classical
      ext m
      rw [coeff_Lq, coeff_mul_X', coeff_mul_X']
      split_ifs
      · rw [coeff_Lq]
      · simp
    rw [this, map_mul, eval_X, hp, map_mul, eval_X, mul_comm (eval _ p), C_mul', map_smul,
      smul_eq_mul, mul_comm]

/-- The functional applied to the `Y`-coefficients. -/
def Lf (ℓ : Pn →ₗ[F] F) (p : Bi) : Pn := Lq ℓ (sumAlgEquiv F (Fin n) (Fin n) p)

/-- Evaluation of `Z` at `a`, keeping `Y`. -/
def evZ (a : Fin n → F) : Bi →ₐ[F] Pn := aeval (Sum.elim (fun i => C (a i)) X)

lemma sumAlgEquiv_rename_inl (c : Pn) :
    sumAlgEquiv F (Fin n) (Fin n) (rename Sum.inl c) = map C c := by
  have := congrArg (fun φ => φ c) (sumAlgEquiv_comp_rename_inl (R := F) (S₁ := Fin n) (S₂ := Fin n))
  simpa [mapAlgHom_apply, Algebra.ofId_apply, algebraMap_eq] using this

lemma sumAlgEquiv_rename_inr (h : Pn) :
    sumAlgEquiv F (Fin n) (Fin n) (rename Sum.inr h) = C h := by
  have := congrArg (fun φ => φ h) (sumAlgEquiv_comp_rename_inr (R := F) (S₁ := Fin n) (S₂ := Fin n))
  simpa [IsScalarTower.toAlgHom_apply, algebraMap_eq] using this

lemma Lf_add (ℓ : Pn →ₗ[F] F) (p q : Bi) : Lf ℓ (p + q) = Lf ℓ p + Lf ℓ q := by
  rw [Lf, map_add, Lq_add]; rfl

lemma Lf_sub (ℓ : Pn →ₗ[F] F) (p q : Bi) : Lf ℓ (p - q) = Lf ℓ p - Lf ℓ q := by
  rw [Lf, map_sub, Lq_sub]; rfl

lemma Lf_sum {ι : Type*} (ℓ : Pn →ₗ[F] F) (s : Finset ι) (q : ι → Bi) :
    Lf ℓ (∑ i ∈ s, q i) = ∑ i ∈ s, Lf ℓ (q i) := by
  rw [Lf, map_sum, Lq_sum]; rfl

lemma Lf_inl_mul (ℓ : Pn →ₗ[F] F) (c : Pn) (p : Bi) :
    Lf ℓ (rename Sum.inl c * p) = c * Lf ℓ p := by
  rw [Lf, map_mul, sumAlgEquiv_rename_inl, Lq_map_mul]; rfl

lemma Lf_inr_mul (ℓ : Pn →ₗ[F] F) (h : Pn) (p : Bi) :
    Lf ℓ (rename Sum.inr h * p) = Lf (ℓ ∘ₗ LinearMap.mulLeft F h) p := by
  rw [Lf, map_mul, sumAlgEquiv_rename_inr, Lq_C_mul]; rfl

lemma evZ_eq (a : Fin n → F) (p : Bi) :
    evZ a p = eval (fun i => C (a i)) (sumAlgEquiv F (Fin n) (Fin n) p) := by
  induction p using MvPolynomial.induction_on with
  | C r => simp [evZ, sumAlgEquiv_C_inl]
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p v hp =>
    rw [map_mul, map_mul, map_mul, hp]
    cases v with
    | inl i => simp [evZ, sumAlgEquiv_X_inl]
    | inr j => simp [evZ, sumAlgEquiv_X_inr]

lemma eval_Lf (ℓ : Pn →ₗ[F] F) (a : Fin n → F) (p : Bi) : eval a (Lf ℓ p) = ℓ (evZ a p) := by
  rw [Lf, eval_Lq, evZ_eq]

lemma totalDegree_Lf (ℓ : Pn →ₗ[F] F) (p : Bi) : (Lf ℓ p).totalDegree ≤ p.totalDegree := by
  classical
  refine le_trans ?_ (totalDegree_algHom_le (sumAlgEquiv F (Fin n) (Fin n)).toAlgHom
    (fun v => ?_) p)
  · unfold Lf Lq totalDegree
    exact Finset.sup_mono (Finsupp.support_mapRange (hf := map_zero ℓ))
  · cases v with
    | inl i =>
      show (sumAlgEquiv F (Fin n) (Fin n) (X (Sum.inl i))).totalDegree ≤ 1
      rw [sumAlgEquiv_X_inl, totalDegree_X]
    | inr j =>
      show (sumAlgEquiv F (Fin n) (Fin n) (X (Sum.inr j))).totalDegree ≤ 1
      rw [sumAlgEquiv_X_inr, totalDegree_C]
      exact zero_le_one


/-- `L_ℓ` sends `(P(Z), P(Y))` into `(P)` when `ℓ` vanishes on `(P)`. -/
lemma Lf_mem (P : Fin n → Pn) (ℓ : Pn →ₗ[F] F) (hℓ : ∀ w ∈ Ideal.span (Set.range P), ℓ w = 0) {u : Bi} (hu : u ∈ bideal P) :
    Lf ℓ u ∈ Ideal.span (Set.range P) := by
  rw [bideal, Ideal.span_union, Submodule.mem_sup] at hu
  obtain ⟨u₁, h₁, u₂, h₂, rfl⟩ := hu
  rw [Lf_add]
  refine add_mem ?_ ?_
  · obtain ⟨c, rfl⟩ := (Ideal.mem_span_range_iff_exists_fun).mp h₁
    rw [Lf_sum]
    refine Ideal.sum_mem _ fun j _ => ?_
    rw [mul_comm, Lf_inl_mul]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨j, rfl⟩)
  · obtain ⟨c, rfl⟩ := (Ideal.mem_span_range_iff_exists_fun).mp h₂
    rw [Lf_sum]
    refine Ideal.sum_mem _ fun j _ => ?_
    rw [mul_comm, Lf_inr_mul]
    have : ℓ ∘ₗ LinearMap.mulLeft F (P j) = 0 := by
      ext w
      exact hℓ _ (Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨j, rfl⟩))
    rw [this, Lf, Lq_lzero]
    exact zero_mem _

/-- The set `Γ = {f : f ≡ L_ℓ(det M) mod (P) for some ℓ vanishing on (P)}`. -/
def GamSet (P : Fin n → Pn) : Set Pn :=
  {f | ∃ ℓ : Pn →ₗ[F] F, (∀ w ∈ Ideal.span (Set.range P), ℓ w = 0) ∧
    f - Lf ℓ (bezMat P).det ∈ Ideal.span (Set.range P)}

lemma mem_GamSet (P : Fin n → Pn) {f : Pn} : f ∈ GamSet P ↔
    ∃ ℓ : Pn →ₗ[F] F, (∀ w ∈ Ideal.span (Set.range P), ℓ w = 0) ∧ f - Lf ℓ (bezMat P).det ∈ Ideal.span (Set.range P) := Iff.rfl

/-- `Γ` is an ideal (mult.tex 349–350, in the form used here). -/
def Gam (P : Fin n → Pn) : Ideal Pn where
  carrier := GamSet P
  add_mem' := by
    intro f g hf hg
    rw [mem_GamSet P] at hf hg ⊢
    obtain ⟨ℓ₁, h₁, hf⟩ := hf
    obtain ⟨ℓ₂, h₂, hg⟩ := hg
    refine ⟨ℓ₁ + ℓ₂, fun w hw => by rw [LinearMap.add_apply, h₁ w hw, h₂ w hw, add_zero], ?_⟩
    have : Lf (ℓ₁ + ℓ₂) (bezMat P).det = Lf ℓ₁ (bezMat P).det + Lf ℓ₂ (bezMat P).det :=
      Lq_ladd _ _ _
    rw [this, show f + g - (Lf ℓ₁ (bezMat P).det + Lf ℓ₂ (bezMat P).det) =
      (f - Lf ℓ₁ (bezMat P).det) + (g - Lf ℓ₂ (bezMat P).det) by ring]
    exact add_mem hf hg
  zero_mem' := by
    rw [mem_GamSet P]
    refine ⟨0, fun _ _ => rfl, ?_⟩
    rw [Lf, Lq_lzero, sub_zero]
    exact zero_mem _
  smul_mem' := by
    intro h f hf
    rw [mem_GamSet P] at hf ⊢
    obtain ⟨ℓ, hℓ, hf⟩ := hf
    refine ⟨ℓ ∘ₗ LinearMap.mulLeft F h, fun w hw => hℓ _ (Ideal.mul_mem_left _ _ hw), ?_⟩
    have key : h * Lf ℓ (bezMat P).det - Lf (ℓ ∘ₗ LinearMap.mulLeft F h) (bezMat P).det ∈ Ideal.span (Set.range P) := by
      rw [← Lf_inl_mul, ← Lf_inr_mul, ← Lf_sub, ← sub_mul]
      exact Lf_mem P ℓ hℓ (diag_mem P h)
    have : h • f - Lf (ℓ ∘ₗ LinearMap.mulLeft F h) (bezMat P).det =
        h * (f - Lf ℓ (bezMat P).det) +
          (h * Lf ℓ (bezMat P).det - Lf (ℓ ∘ₗ LinearMap.mulLeft F h) (bezMat P).det) := by
      rw [smul_eq_mul]; ring
    rw [this]
    exact add_mem (Ideal.mul_mem_left _ _ hf) key

/-- Translation `Y ↦ Y + a`. -/
def trans (a : Fin n → F) : Pn ≃ₐ[F] Pn :=
  AlgEquiv.ofAlgHom (aeval fun i => X i + C (a i)) (aeval fun i => X i - C (a i))
    (by ext i; simp) (by ext i; simp)

lemma trans_y (a : Fin n → F) (i : Fin n) : trans a (X i - C (a i)) = X i := by
  simp [trans]

lemma trans_X (a : Fin n → F) (i : Fin n) : trans a (X i) = X i + C (a i) := by
  simp [trans]

lemma trans_C (a : Fin n → F) (r : F) : trans a (C r) = C r := by
  simp [trans]

lemma eval_zero_trans (a : Fin n → F) (s : Pn) : eval 0 (trans a s) = eval a s := by
  induction s using MvPolynomial.induction_on with
  | C r => rw [trans_C, eval_C, eval_C]
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add]
  | mul_X p i hp => rw [map_mul, map_mul, map_mul, hp, trans_X]; simp

lemma mem_seg_iff (a : Fin n → F) (k : Fin n) (f : Pn) :
    f ∈ seg (fun i => X i - C (a i)) k ↔ trans a f ∈ Ideal.span (X '' {i | i < k}) := by
  have hmap : Ideal.map (trans a) (seg (fun i => X i - C (a i)) k) =
      Ideal.span (X '' {i | i < k}) := by
    rw [seg, Ideal.map_span]
    congr 1
    ext g
    simp only [Set.mem_image, Set.mem_range, Set.mem_setOf_eq, Subtype.exists, exists_prop]
    constructor
    · rintro ⟨_, ⟨i, hi, rfl⟩, rfl⟩
      exact ⟨i, hi, (trans_y a i).symm⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨_, ⟨i, hi, rfl⟩, trans_y a i⟩
  rw [← hmap, Ideal.mem_map_of_equiv]
  constructor
  · intro h
    exact ⟨f, h, rfl⟩
  · rintro ⟨g, hg, hgf⟩
    rwa [(trans a).injective hgf] at hg

lemma reg_y (a : Fin n → F) (k : Fin n) (f : Pn)
    (h : (X k - C (a k)) * f ∈ seg (fun i => X i - C (a i)) k) :
    f ∈ seg (fun i => X i - C (a i)) k := by
  classical
  rw [mem_seg_iff] at h ⊢
  rw [map_mul, trans_y, mem_ideal_span_X_image] at h
  rw [mem_ideal_span_X_image]
  intro m hm
  obtain ⟨i, hi, hmi⟩ := h (Finsupp.single k 1 + m) (by
    rw [support_X_mul]
    exact Finset.mem_map_of_mem _ hm)
  refine ⟨i, hi, ?_⟩
  have hik : i ≠ k := ne_of_lt hi
  simpa [Finsupp.single_apply, hik.symm] using hmi

/-- The class of `det M(a, Y)` modulo `(P)` is nonzero at an isolated zero `a`
(mult.tex 313–347). -/
theorem det_notMem (P : Fin n → Pn) (a : Fin n → F) (hPa : ∀ i, eval a (P i) = 0) (s : Pn) (hs : eval a s ≠ 0)
    (N : ℕ) (hN : 1 ≤ N) (hsN : ∀ i, s * (X i - C (a i)) ^ N ∈ Ideal.span (Set.range P)) :
    evZ a (bezMat P).det ∉ Ideal.span (Set.range P) := by
  classical
  set y : Fin n → Pn := fun i => X i - C (a i) with hy
  set Ma : Matrix (Fin n) (Fin n) Pn := (bezMat P).map (evZ a) with hMa
  have hdet : evZ a (bezMat P).det = Ma.det := by
    rw [hMa, ← AlgHom.coe_toRingHom, RingHom.map_det]; rfl
  have hMy : Ma *ᵥ y = P := by
    funext i
    have h := congrArg (evZ a) (bezMat_mulVec P i)
    simp only [mulVec, dotProduct, map_sum, map_mul, map_sub] at h
    simp only [mulVec, dotProduct, hMa, Matrix.map_apply, hy]
    have e1 : ∀ j, evZ a (Zv j) = C (a j) := fun j => by simp [evZ]
    have e2 : ∀ j, evZ a (Yv j) = X j := fun j => by simp [evZ]
    have key : ∀ p : Pn, (aeval (R := F) (fun j => (C (a j) : Pn)) p : Pn) = C (eval a p) := by
      intro p
      induction p using MvPolynomial.induction_on with
      | C r => simp
      | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
      | mul_X p j hp => rw [map_mul, map_mul, map_mul, hp, aeval_X, eval_X]
    have e3 : evZ a (rename Sum.inl (P i)) = C (eval a (P i)) := by
      rw [evZ, aeval_rename, Sum.elim_comp_inl]
      exact key (P i)
    have e4 : evZ a (rename Sum.inr (P i)) = P i := by
      rw [evZ, aeval_rename]
      have : (Sum.elim (fun i => C (a i)) X ∘ Sum.inr : Fin n → Pn) = X := rfl
      rw [this, aeval_X_left_apply]
    simp only [e1, e2, e3, e4, hPa, map_zero, zero_sub] at h
    rw [← neg_neg (P i), ← h, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  choose B hB using fun i => (Ideal.mem_span_range_iff_exists_fun).mp (hsN i)
  set Bm : Matrix (Fin n) (Fin n) Pn := Matrix.of B with hBm
  have hBP : Bm *ᵥ P = fun i => s * y i ^ N := by
    funext i
    simp only [mulVec, dotProduct, hBm, of_apply]
    exact hB i
  set JN : Ideal Pn := Ideal.span (Set.range fun i => y i ^ N) with hJN
  have hU : (Bm * Ma) *ᵥ y = Matrix.diagonal (fun i => s * y i ^ (N - 1)) *ᵥ y := by
    rw [← mulVec_mulVec, hMy, hBP]
    funext i
    rw [mulVec_diagonal, mul_assoc, ← pow_succ, Nat.sub_add_cancel hN]
  have hV : ∀ l, (Matrix.diagonal (fun i => s * y i ^ (N - 1)) *ᵥ y) l ∈ JN := by
    intro l
    rw [mulVec_diagonal, mul_assoc, ← pow_succ, Nat.sub_add_cancel hN]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨l, rfl⟩)
  have hcong := det_congr y (fun k f hf => reg_y a k f hf) JN _ _ hU hV
  rw [det_diagonal, det_mul] at hcong
  intro hmem
  rw [hdet] at hmem
  have hBJ : ∀ w ∈ Ideal.span (Set.range P), Bm.det * w ∈ JN := by
    intro w hw
    obtain ⟨c, rfl⟩ := (Ideal.mem_span_range_iff_exists_fun).mp hw
    rw [Finset.mul_sum]
    refine Ideal.sum_mem _ fun j _ => ?_
    have hj : Bm.det * P j = (adjugate Bm *ᵥ (Bm *ᵥ P)) j := by
      rw [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec, Pi.smul_apply, smul_eq_mul]
    rw [mul_left_comm, hj, hBP]
    refine Ideal.mul_mem_left _ _ ?_
    simp only [mulVec, dotProduct]
    exact Ideal.sum_mem _ fun l _ => Ideal.mul_mem_left _ _
      (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨l, rfl⟩))
  have h1 := hBJ _ hmem
  have h2 : ∏ i, s * y i ^ (N - 1) ∈ JN := by
    have := add_mem hcong h1
    rwa [sub_add_cancel] at this
  -- translate to the origin and read off one coefficient
  have hT : trans a (∏ i, s * y i ^ (N - 1)) ∈ Ideal.span
      ((fun m => monomial m (1 : F)) '' Set.range fun i => Finsupp.single i N) := by
    have hmapJ : Ideal.map (trans a) JN = Ideal.span
        ((fun m => monomial m (1 : F)) '' Set.range fun i => Finsupp.single i N) := by
      rw [hJN, Ideal.map_span, ← Set.range_comp, ← Set.range_comp]
      have : (⇑(trans a) ∘ fun i => y i ^ N) = ((fun m => monomial m (1 : F)) ∘
          fun i => Finsupp.single i N) := by
        funext i
        simp only [Function.comp, map_pow, hy, trans_y, X_pow_eq_monomial]
      rw [this]
    rw [← hmapJ]
    exact Ideal.mem_map_of_mem _ h2
  set mstar : Fin n →₀ ℕ := ∑ i, Finsupp.single i (N - 1) with hmstar
  have hprod : trans a (∏ i, s * y i ^ (N - 1)) = trans a s ^ n * monomial mstar 1 := by
    rw [map_prod]
    simp only [map_mul, map_pow, hy, trans_y]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    congr 1
    rw [hmstar]
    induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
    | empty => simp
    | insert j t hj ih =>
      rw [Finset.prod_insert hj, Finset.sum_insert hj, ih, X_pow_eq_monomial, monomial_mul_monomial, one_mul]
  rw [hprod, mem_ideal_span_monomial_image] at hT
  have hcoeff : (trans a s ^ n * monomial mstar 1).coeff mstar ≠ 0 := by
    rw [coeff_mul_monomial', if_pos le_rfl, tsub_self, mul_one, ← constantCoeff_eq, map_pow,
      constantCoeff_eq]
    have : (trans a s).coeff 0 = eval a s := by
      rw [← eval_zero_trans, eval_zero, constantCoeff_eq]
    rw [this]
    exact pow_ne_zero _ hs
  obtain ⟨si, ⟨i, rfl⟩, hle⟩ := hT mstar (mem_support_iff.mpr hcoeff)
  have hmi : mstar i = N - 1 := by
    rw [hmstar, Finsupp.finsetSum_apply]
    simp only [Finsupp.single_apply, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have := hle i
  rw [hmi, Finsupp.single_eq_same] at this
  omega

/-- **Interpolation** (mult.tex 348–352, in the form used here): if every zero of `I` is an isolated
zero of `P` in the multiplier form, every polynomial is congruent modulo `I` to one of degree
`≤ n(b−1)`. -/
theorem interp [IsAlgClosed F] (P : Fin n → Pn) {b : ℕ} (hP : ∀ i, (P i).totalDegree ≤ b)
    (I : Ideal Pn) (hPI : Ideal.span (Set.range P) ≤ I)
    (hiso : ∀ a : Fin n → F, (∀ f ∈ I, eval a f = 0) →
      ∃ s : Pn, eval a s ≠ 0 ∧ ∃ N, 1 ≤ N ∧
        ∀ i, s * (X i - C (a i)) ^ N ∈ Ideal.span (Set.range P))
    (f : Pn) : ∃ g : Pn, g.totalDegree ≤ n * (b - 1) ∧ f - g ∈ I := by
  classical
  have htop : Gam P ⊔ I = ⊤ := by
    by_contra hne
    obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ hne
    obtain ⟨a, rfl⟩ := (isMaximal_iff_eq_vanishingIdeal_singleton).mp hm
    have hev : ∀ g, g ∈ vanishingIdeal F {a} → eval a g = 0 := by
      intro g hg
      rw [mem_vanishingIdeal_iff] at hg
      exact hg a rfl
    have hIa : ∀ g ∈ I, eval a g = 0 := fun g hg => hev g (hle (Ideal.mem_sup_right hg))
    obtain ⟨s, hs, N, hN, hsN⟩ := hiso a hIa
    have hPa : ∀ i, eval a (P i) = 0 := fun i => hIa _ (hPI (Ideal.subset_span ⟨i, rfl⟩))
    have hnot : evZ a (bezMat P).det ∉ (Ideal.span (Set.range P)).restrictScalars F :=
      det_notMem P a hPa s hs N hN hsN
    obtain ⟨ℓ, hℓ1, hℓ2⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hnot inferInstance
    have hℓ : ∀ w ∈ Ideal.span (Set.range P), ℓ w = 0 := by
      intro w hw
      have : ℓ w ∈ ((Ideal.span (Set.range P)).restrictScalars F).map ℓ :=
        Submodule.mem_map_of_mem hw
      rwa [hℓ2, Submodule.mem_bot] at this
    have hmemG : Lf ℓ (bezMat P).det ∈ Gam P := by
      show _ ∈ GamSet P
      rw [mem_GamSet]
      exact ⟨ℓ, hℓ, by rw [sub_self]; exact zero_mem _⟩
    have h0 := hev _ (hle (Ideal.mem_sup_left hmemG))
    rw [eval_Lf] at h0
    exact hℓ1 h0
  have hf : f ∈ Gam P ⊔ I := htop ▸ Submodule.mem_top
  obtain ⟨γ, hγ, i, hi, rfl⟩ := Submodule.mem_sup.mp hf
  obtain ⟨ℓ, hℓ, hγℓ⟩ := (mem_GamSet P).mp hγ
  refine ⟨Lf ℓ (bezMat P).det, (totalDegree_Lf _ _).trans (totalDegree_det P hP), ?_⟩
  have : γ + i - Lf ℓ (bezMat P).det = (γ - Lf ℓ (bezMat P).det) + i := by ring
  rw [this]
  exact add_mem (hPI hγℓ) hi

end

end A186
