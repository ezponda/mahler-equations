import AppendixA.HilbertUpper.Rank

/-!
# Run 173 · linear Noether normalization with degree control

For mult.tex 243–262 (II-R10-rc2), "choose `d` general linear coordinates": over an infinite
field `k`, for generators `y` of a `k`-algebra `B` there are algebraically independent linear
combinations `z` of the `y` and finitely many `g ∈ B` with

  `k[y]_{≤ m} ⊆ Σ_g g · k[z]_{≤ m}`   for every `m`

(no shift in degree). One elimination step (`step`) uses the top homogeneous part of a relation
and a point of the infinite field where it does not vanish; `reduce` turns the resulting
relation `u^D = Σ_{i<D} u^i a_i` with `a_i ∈ k[z]_{≤ D-i}` into the filtered inclusion.
-/

noncomputable section

namespace A173

open MvPolynomial OAI.NumberTheory.Transcendence.PeriodRelations.Groebner

universe u v w

section Filtration

variable {k : Type u} [Field k] {B : Type v} [CommRing B] [Algebra k B]

/-- `span (1, z)`, so that `productsLe k z m = gen z ^ m`. -/
def gen {τ : Type*} (z : τ → B) : Submodule k B := Submodule.span k (insert 1 (Set.range z))

lemma productsLe_eq {τ : Type*} (z : τ → B) (m : ℕ) :
    productsLe k z m = gen (k := k) z ^ m := rfl

lemma mem_gen {τ : Type*} (z : τ → B) (i : τ) : z i ∈ gen (k := k) z :=
  Submodule.subset_span (Set.mem_insert_of_mem _ ⟨i, rfl⟩)

lemma one_mem_gen {τ : Type*} (z : τ → B) : (1 : B) ∈ gen (k := k) z :=
  Submodule.subset_span (Set.mem_insert _ _)

lemma productsLe_mono {τ : Type*} (z : τ → B) {a b : ℕ} (h : a ≤ b) :
    productsLe k z a ≤ productsLe k z b := by
  rw [productsLe_eq, productsLe_eq, ← Nat.add_sub_cancel' h, pow_add]
  calc gen (k := k) z ^ a = gen z ^ a * 1 := (mul_one _).symm
    _ ≤ gen z ^ a * gen z ^ (b - a) :=
        mul_le_mul' le_rfl (Submodule.one_le.mpr (one_productsLe k z (b - a)))

/-- `span {g} * P` is the image of `P` under multiplication by `g`. -/
lemma span_mul_eq_map (g : B) (P : Submodule k B) :
    Submodule.span k {g} * P = P.map (LinearMap.mulLeft k g) := by
  ext x
  rw [Submodule.mem_span_singleton_mul, Submodule.mem_map]
  rfl

lemma span_singleton_pow_le (x : B) (j : ℕ) :
    Submodule.span k {x} ^ j ≤ Submodule.span k {x ^ j} := by
  rw [Submodule.span_pow, Set.singleton_pow]

/-- Products of powers of the `z` lie in the expected filtration step. -/
lemma prod_pow_mem {τ : Type*} (z : τ → B) (s : Finset τ) (γ : τ → ℕ) :
    ∏ i ∈ s, z i ^ γ i ∈ productsLe k z (∑ i ∈ s, γ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using one_productsLe k z 0
  | insert a s has ih =>
    rw [Finset.prod_insert has, Finset.sum_insert has, productsLe_eq, pow_add]
    exact Submodule.mul_mem_mul (Submodule.pow_mem_pow _ (mem_gen z a) _) ih

/-- From `u^D = Σ_{i<D} u^i a_i` with `a_i ∈ k[z]_{≤ D-i}`: every product of `m` elements of
`span (z, u)` lies in `Σ_{j<D} u^j · k[z]_{≤ m}`. -/
lemma reduce {τ τ' : Type*} (z : τ → B) (u : B) (D : ℕ) (a : ℕ → B)
    (ha : ∀ i < D, a i ∈ productsLe k z (D - i))
    (hrel : u ^ D = ∑ i ∈ Finset.range D, u ^ i * a i)
    (y : τ' → B) (hy : ∀ i, y i ∈ gen (k := k) z ⊔ Submodule.span k {u}) (m : ℕ) :
    productsLe k y m ≤ ⨆ j : Fin D, Submodule.span k {u ^ (j : ℕ)} * productsLe k z m := by
  set U : Submodule k B := ⨆ j : Fin D, Submodule.span k {u ^ (j : ℕ)} with hU
  have hA : ∀ J, u ^ J ∈ U * productsLe k z J := by
    intro J
    induction J using Nat.strong_induction_on with
    | _ J ih =>
      by_cases hJ : J < D
      · rw [← mul_one (u ^ J)]
        exact Submodule.mul_mem_mul
          (Submodule.mem_iSup_of_mem ⟨J, hJ⟩ (Submodule.mem_span_singleton_self _))
          (one_productsLe k z J)
      · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp hJ)
        rw [pow_add, hrel, Finset.sum_mul]
        refine Submodule.sum_mem _ fun i hi => ?_
        have hi' := Finset.mem_range.mp hi
        rw [show u ^ i * a i * u ^ t = u ^ (t + i) * a i by ring]
        have := Submodule.mul_mem_mul (ih (t + i) (by omega)) (ha i hi')
        rwa [mul_assoc, productsLe_eq, productsLe_eq, ← pow_add,
          show t + i + (D - i) = D + t by omega, ← productsLe_eq] at this
  have hgen : gen (k := k) y ≤ gen (k := k) z ⊔ Submodule.span k {u} := by
    refine Submodule.span_le.mpr ?_
    rintro _ (rfl | ⟨i, rfl⟩)
    · exact Submodule.mem_sup_left (one_mem_gen z)
    · exact hy i
  have hB : ∀ m : ℕ, gen (k := k) y ^ m ≤
      ⨆ j : Fin (m + 1), Submodule.span k {u} ^ (j : ℕ) * gen (k := k) z ^ (m - j) := by
    intro m
    induction m with
    | zero =>
      refine le_iSup_of_le (0 : Fin 1) ?_
      simp
    | succ m ih =>
      rw [pow_succ]
      refine (mul_le_mul' ih hgen).trans ?_
      rw [Submodule.iSup_mul]
      refine iSup_le fun j => ?_
      rw [Submodule.mul_sup]
      refine sup_le ?_ ?_
      · refine le_iSup_of_le ⟨j, by omega⟩ ?_
        rw [mul_assoc, ← pow_succ, show m - (j : ℕ) + 1 = m + 1 - j by omega]
      · refine le_iSup_of_le ⟨j + 1, by omega⟩ ?_
        rw [show m + 1 - ((j : ℕ) + 1) = m - j by omega, pow_succ, mul_right_comm]
  rw [productsLe_eq]
  refine (hB m).trans (iSup_le fun j => ?_)
  have hj : Submodule.span k {u} ^ (j : ℕ) ≤ U * productsLe k z j :=
    (span_singleton_pow_le u j).trans
      ((Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (hA j))))
  calc Submodule.span k {u} ^ (j : ℕ) * gen (k := k) z ^ (m - j)
      ≤ U * productsLe k z j * gen z ^ (m - j) := mul_le_mul' hj le_rfl
    _ = U * productsLe k z m := by
        rw [mul_assoc, productsLe_eq, productsLe_eq, ← pow_add,
          show (j : ℕ) + (m - j) = m by omega]
    _ = ⨆ j : Fin D, Submodule.span k {u ^ (j : ℕ)} * productsLe k z m := by
        rw [hU, Submodule.iSup_mul]

end Filtration

section Homogeneous

variable {k : Type u} [Field k]

/-- A homogeneous polynomial of degree `D`: its coefficient at `X_a^D` is its value at `e_a`. -/
lemma coeff_single_eq_eval {ν : Type*} [Fintype ν] [DecidableEq ν] {h : MvPolynomial ν k}
    {D : ℕ} (hh : h.IsHomogeneous D) (a : ν) :
    AddMonoidAlgebra.coeff h (Finsupp.single a D) = eval (Pi.single a 1) h := by
  rw [eval_eq', Finset.sum_eq_single (Finsupp.single a D)]
  · rw [Fintype.prod_eq_single a]
    · simp
    · intro i hi; simp [Finsupp.single_eq_of_ne hi, Pi.single_eq_of_ne hi]
  · intro β hβ hne
    have hdeg := hh (mem_support_iff.mp hβ)
    obtain ⟨i, hia, hi⟩ : ∃ i, i ≠ a ∧ β i ≠ 0 := by
      by_contra hc
      push Not at hc
      apply hne
      have hβa : β = Finsupp.single a (β a) := by
        ext i
        by_cases hi : i = a
        · subst hi; simp
        · rw [hc i hi, Finsupp.single_eq_of_ne hi]
      rw [hβa, Finsupp.weight_single, Pi.one_apply, smul_eq_mul, mul_one] at hdeg
      rw [hβa, hdeg]
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by
      rw [Pi.single_eq_of_ne hia, zero_pow hi]), mul_zero]
  · intro h0
    rw [notMem_support_iff.mp h0, zero_mul]

lemma homogeneousComponent_totalDegree_ne_zero {ν : Type*} {f : MvPolynomial ν k}
    (hf : f ≠ 0) : homogeneousComponent f.totalDegree f ≠ 0 := by
  obtain ⟨β, hβ, hβd⟩ := Finset.exists_mem_eq_sup f.support (support_nonempty.mpr hf)
    (fun s => s.sum fun _ e => e)
  intro h0
  have := coeff_homogeneousComponent f.totalDegree f β
  rw [h0, if_pos (show β.degree = f.totalDegree by rw [totalDegree, hβd]; rfl)] at this
  have h00 : AddMonoidAlgebra.coeff (0 : MvPolynomial ν k) β = 0 := by simp
  exact mem_support_iff.mp hβ (this.symm.trans h00)

lemma eval_aeval' {ν ν' : Type*} (x : ν' → k) (L : ν → MvPolynomial ν' k)
    (p : MvPolynomial ν k) : eval x (aeval L p) = eval (fun i => eval x (L i)) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp only [aeval_C, algebraMap_eq, eval_C]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, aeval_X, eval_X, hp]

/-- `X_i ↦ X_i + w_i X_last` (`i ≠ last`), `X_last ↦ w_last X_last`. -/
def lin {n : ℕ} (w : Fin (n + 1) → k) (i : Fin (n + 1)) : MvPolynomial (Fin (n + 1)) k :=
  if i = Fin.last n then C (w i) * X (Fin.last n) else X i + C (w i) * X (Fin.last n)

lemma lin_isHomogeneous {n : ℕ} (w : Fin (n + 1) → k) (i : Fin (n + 1)) :
    (lin w i).IsHomogeneous 1 := by
  unfold lin
  split_ifs
  · exact (isHomogeneous_X k _).C_mul _
  · exact (isHomogeneous_X k _).add ((isHomogeneous_X k _).C_mul _)

lemma eval_single_lin {n : ℕ} (w : Fin (n + 1) → k) (i : Fin (n + 1)) :
    eval (Pi.single (Fin.last n) 1) (lin w i) = w i := by
  unfold lin
  split_ifs with h
  · simp
  · simp [Pi.single_eq_of_ne h]

variable [Infinite k]

lemma exists_point {n : ℕ} {g : MvPolynomial (Fin (n + 1)) k} (hg : g ≠ 0) :
    ∃ w : Fin (n + 1) → k, w (Fin.last n) ≠ 0 ∧ eval w g ≠ 0 := by
  by_contra h
  push Not at h
  apply mul_ne_zero (X_ne_zero (Fin.last n)) hg
  apply MvPolynomial.funext
  intro w
  rw [eval_mul, eval_X, map_zero]
  by_cases hw : w (Fin.last n) = 0
  · rw [hw, zero_mul]
  · rw [h w hw, mul_zero]

/-- The coefficient of `X_last^D` after the change of variables is `f_D(w) ≠ 0`. -/
lemma coeff_lin_ne_zero {n : ℕ} {f : MvPolynomial (Fin (n + 1)) k} (w : Fin (n + 1) → k)
    (hw : eval w (homogeneousComponent f.totalDegree f) ≠ 0) :
    AddMonoidAlgebra.coeff (aeval (lin w) f) (Finsupp.single (Fin.last n) f.totalDegree) ≠ 0 := by
  classical
  set D := f.totalDegree
  have hsum : aeval (lin w) f =
      ∑ j ∈ Finset.range (D + 1), aeval (lin w) (homogeneousComponent j f) := by
    conv_lhs => rw [← sum_homogeneousComponent f]
    rw [map_sum]
  rw [hsum, coeff_sum, Finset.sum_eq_single D]
  · have hh := (homogeneousComponent_isHomogeneous D f).aeval (lin w) (lin_isHomogeneous w)
    rw [one_mul] at hh
    rw [coeff_single_eq_eval hh, eval_aeval',
      show (fun i => eval (Pi.single (Fin.last n) 1) (lin w i)) = w from
        funext (eval_single_lin w)]
    exact hw
  · intro j _ hj
    have hh := (homogeneousComponent_isHomogeneous j f).aeval (lin w) (lin_isHomogeneous w)
    rw [one_mul] at hh
    by_contra h0
    have := hh h0
    rw [Finsupp.weight_single, Pi.one_apply, smul_eq_mul, mul_one] at this
    exact hj this.symm
  · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self D)) h

end Homogeneous

section Step

variable {k : Type u} [Field k] [Infinite k] {B : Type v} [CommRing B] [Algebra k B]

/-- One elimination step of the linear Noether normalization. -/
theorem step {n : ℕ} (y : Fin (n + 1) → B) (hy : ¬ AlgebraicIndependent k y) :
    ∃ (z : Fin n → B) (u : B) (D : ℕ), (∀ i, z i ∈ Submodule.span k (Set.range y)) ∧
      u ∈ Submodule.span k (Set.range y) ∧
      ∀ m, productsLe k y m ≤
        ⨆ j : Fin D, Submodule.span k {u ^ (j : ℕ)} * productsLe k z m := by
  classical
  rw [algebraicIndependent_iff] at hy
  push Not at hy
  obtain ⟨f, hfy, hf0⟩ := hy
  obtain ⟨w, hwl, hw⟩ := exists_point (homogeneousComponent_totalDegree_ne_zero hf0)
  set D := f.totalDegree with hD
  set u : B := (w (Fin.last n))⁻¹ • y (Fin.last n) with hu
  set v : Fin (n + 1) → B := fun i => if i = Fin.last n then u else y i - w i • u with hvdef
  set z : Fin n → B := fun i => v (Fin.castSucc i) with hzdef
  set g := aeval (lin w) f with hgdef
  have hyl : w (Fin.last n) • u = y (Fin.last n) := by
    rw [hu, smul_smul, mul_inv_cancel₀ hwl, one_smul]
  have hzv : ∀ i : Fin n, z i = y (Fin.castSucc i) - w (Fin.castSucc i) • u := fun i => by
    simp only [hzdef, hvdef, Fin.castSucc_ne_last, ite_false]
  have hvl : v (Fin.last n) = u := by simp [hvdef]
  have hv : ∀ i, aeval v (lin w i) = y i := by
    intro i
    unfold lin
    by_cases hi : i = Fin.last n
    · rw [if_pos hi, map_mul, aeval_C, aeval_X, hvl, ← Algebra.smul_def, hi, hyl]
    · rw [if_neg hi, map_add, map_mul, aeval_C, aeval_X, aeval_X, hvl, ← Algebra.smul_def]
      simp [hvdef, hi]
  have hg0 : aeval v g = 0 := by
    rw [hgdef, ← AlgHom.comp_apply, comp_aeval, show (fun i => aeval v (lin w i)) = y from
      funext hv]
    exact hfy
  have hgdeg : g.totalDegree ≤ D := by
    have := A167.totalDegree_aeval_le (lin w) (q := 1)
      (fun i => (lin_isHomogeneous w i).totalDegree_le) f
    rwa [one_mul] at this
  set β₀ : Fin (n + 1) →₀ ℕ := Finsupp.single (Fin.last n) D with hβ₀
  set c := AddMonoidAlgebra.coeff g β₀ with hc
  have hc0 : c ≠ 0 := coeff_lin_ne_zero w hw
  set Z : (Fin (n + 1) →₀ ℕ) → B := fun β => ∏ i : Fin n, z i ^ β (Fin.castSucc i) with hZ
  have hmono : ∀ β : Fin (n + 1) →₀ ℕ,
      (β.prod fun i e => v i ^ e) = Z β * u ^ β (Fin.last n) := by
    intro β
    rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_castSucc, hvl]
  have hZ0 : Z β₀ = 1 := by
    simp only [hZ, hβ₀]
    exact Finset.prod_eq_one fun i _ => by
      rw [Finsupp.single_eq_of_ne (Fin.castSucc_ne_last i), pow_zero]
  have hβ₀l : β₀ (Fin.last n) = D := by simp [hβ₀]
  have hmem0 : β₀ ∈ g.support := mem_support_iff.mpr hc0
  have hsplit : ∀ β ∈ g.support, (∑ i : Fin n, β (Fin.castSucc i)) + β (Fin.last n) ≤ D := by
    intro β hβ
    have h1 := (le_totalDegree hβ).trans hgdeg
    have h2 : (β.sum fun _ e => e) = ∑ i, β i := by rw [← Finsupp.degree_eq_sum]; rfl
    rw [h2, Fin.sum_univ_castSucc] at h1
    exact h1
  have hlt : ∀ β ∈ g.support.erase β₀, β (Fin.last n) < D := by
    intro β hβ
    obtain ⟨hne, hβs⟩ := Finset.mem_erase.mp hβ
    have h1 := hsplit β hβs
    by_contra hge
    push Not at hge
    apply hne
    have h0 : ∀ i : Fin n, β (Fin.castSucc i) = 0 := fun i => by
      have := Finset.single_le_sum (f := fun i : Fin n => β (Fin.castSucc i))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      omega
    ext i
    induction i using Fin.lastCases with
    | last => rw [hβ₀, Finsupp.single_eq_same]; omega
    | cast i => rw [h0 i, hβ₀, Finsupp.single_eq_of_ne (Fin.castSucc_ne_last i)]
  have hZmem : ∀ β ∈ g.support, Z β ∈ productsLe k z (D - β (Fin.last n)) := by
    intro β hβ
    exact productsLe_mono z (by have := hsplit β hβ; omega) (prod_pow_mem z Finset.univ _)
  set E := g.support.erase β₀ with hE
  set a : ℕ → B := fun i =>
    -(c⁻¹ • ∑ β ∈ E with β (Fin.last n) = i, AddMonoidAlgebra.coeff g β • Z β) with hadef
  have hexp : aeval v g = c • u ^ D +
      ∑ β ∈ E, AddMonoidAlgebra.coeff g β • (Z β * u ^ β (Fin.last n)) := by
    conv_lhs => rw [g.as_sum]
    rw [map_sum, ← Finset.add_sum_erase _ _ hmem0]
    congr 1
    · rw [aeval_monomial, hmono, hZ0, one_mul, hβ₀l, ← Algebra.smul_def]
    · refine Finset.sum_congr rfl fun β _ => ?_
      rw [aeval_monomial, hmono, ← Algebra.smul_def]
  have hfib : ∑ β ∈ E, AddMonoidAlgebra.coeff g β • (Z β * u ^ β (Fin.last n)) =
      ∑ i ∈ Finset.range D, u ^ i *
        ∑ β ∈ E with β (Fin.last n) = i, AddMonoidAlgebra.coeff g β • Z β := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun β => β (Fin.last n))
      (t := Finset.range D) (fun β hβ => Finset.mem_range.mpr (hlt β hβ))]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun β hβ => ?_
    rw [(Finset.mem_filter.mp hβ).2, mul_smul_comm, mul_comm (u ^ i)]
  have hrel : u ^ D = ∑ i ∈ Finset.range D, u ^ i * a i := by
    have h := hg0
    rw [hexp, hfib] at h
    have h2 : c • u ^ D = -∑ i ∈ Finset.range D, u ^ i *
        ∑ β ∈ E with β (Fin.last n) = i, AddMonoidAlgebra.coeff g β • Z β :=
      eq_neg_of_add_eq_zero_left h
    calc u ^ D = c⁻¹ • (c • u ^ D) := by rw [smul_smul, inv_mul_cancel₀ hc0, one_smul]
      _ = _ := by
        rw [h2, smul_neg, Finset.smul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hadef, mul_neg, mul_smul_comm]
  have ha : ∀ i < D, a i ∈ productsLe k z (D - i) := by
    intro i _
    refine Submodule.neg_mem _ (Submodule.smul_mem _ _ (Submodule.sum_mem _ fun β hβ => ?_))
    obtain ⟨hβE, hβi⟩ := Finset.mem_filter.mp hβ
    have := hZmem β (Finset.mem_of_mem_erase hβE)
    rw [hβi] at this
    exact Submodule.smul_mem _ _ this
  refine ⟨z, u, D, fun i => ?_, ?_, reduce z u D a ha hrel y ?_⟩
  · rw [hzv]
    exact Submodule.sub_mem _ (Submodule.subset_span ⟨_, rfl⟩)
      (Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)))
  · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
  · intro i
    induction i using Fin.lastCases with
    | last =>
      rw [← hyl]
      exact Submodule.mem_sup_right (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self u))
    | cast i =>
      have : y (Fin.castSucc i) = z i + w (Fin.castSucc i) • u := by rw [hzv]; abel
      rw [this]
      exact Submodule.add_mem _ (Submodule.mem_sup_left (mem_gen z i))
        (Submodule.mem_sup_right (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self u)))

/-- Linear Noether normalization with degree control (indexing by `Fin n`). -/
theorem noether_fin [Nontrivial B] : ∀ (n : ℕ) (y : Fin n → B), ∃ (e : ℕ) (z : Fin e → B),
    AlgebraicIndependent k z ∧ (∀ i, z i ∈ Submodule.span k (Set.range y)) ∧
    ∃ G : Finset B, ∀ m, productsLe k y m ≤
      ⨆ g ∈ G, Submodule.span k {g} * productsLe k z m := by
  classical
  have hone : ∀ {e : ℕ} (z : Fin e → B) (m : ℕ), productsLe k z m ≤
      ⨆ g ∈ ({1} : Finset B), Submodule.span k {g} * productsLe k z m := fun z m =>
    le_iSup₂_of_le 1 (Finset.mem_singleton_self 1) (by rw [← Submodule.one_eq_span, one_mul])
  intro n
  induction n with
  | zero =>
    intro y
    exact ⟨0, y, algebraicIndependent_empty_type, fun i => Submodule.subset_span ⟨i, rfl⟩,
      {1}, hone y⟩
  | succ n ih =>
    intro y
    by_cases hy : AlgebraicIndependent k y
    · exact ⟨n + 1, y, hy, fun i => Submodule.subset_span ⟨i, rfl⟩, {1}, hone y⟩
    · obtain ⟨z, u, D, hz, _, hred⟩ := step y hy
      obtain ⟨e, w, hw, hwz, G', hG'⟩ := ih z
      refine ⟨e, w, hw, fun i => ?_,
        (Finset.univ ×ˢ G').image (fun p : Fin D × B => u ^ (p.1 : ℕ) * p.2), fun m => ?_⟩
      · exact Submodule.span_le.mpr (by rintro _ ⟨j, rfl⟩; exact hz j) (hwz i)
      · refine (hred m).trans (iSup_le fun j => ?_)
        refine (mul_le_mul' le_rfl (hG' m)).trans ?_
        simp only [Submodule.mul_iSup]
        refine iSup₂_le fun g hg => ?_
        rw [← mul_assoc, Submodule.span_mul_span, Set.singleton_mul_singleton]
        exact le_iSup₂_of_le (u ^ (j : ℕ) * g)
          (Finset.mem_image.mpr ⟨(j, g), Finset.mem_product.mpr ⟨Finset.mem_univ _, hg⟩, rfl⟩)
          le_rfl

/-- Linear Noether normalization with degree control. -/
theorem noether [Nontrivial B] {σ : Type*} [Fintype σ] (y : σ → B) : ∃ (e : ℕ) (z : Fin e → B),
    AlgebraicIndependent k z ∧ (∀ i, z i ∈ Submodule.span k (Set.range y)) ∧
    ∃ G : Finset B, ∀ m, productsLe k y m ≤
      ⨆ g ∈ G, Submodule.span k {g} * productsLe k z m := by
  set eqv := Fintype.equivFin σ
  have hr : Set.range (y ∘ eqv.symm) = Set.range y := eqv.symm.surjective.range_comp y
  obtain ⟨e, z, hz, hzs, G, hG⟩ := noether_fin (k := k) _ (y ∘ eqv.symm)
  refine ⟨e, z, hz, fun i => hr ▸ hzs i, G, fun m => ?_⟩
  have : productsLe k y m = productsLe k (y ∘ eqv.symm) m := by
    rw [productsLe_eq, productsLe_eq, gen, gen, hr]
  rw [this]
  exact hG m

end Step

end A173
