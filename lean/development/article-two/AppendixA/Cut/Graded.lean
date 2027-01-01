import AppendixA.HilbertUpper.Noether

/-!
# Run 192 · graded linear Noether normalization

Round 173 (`A173.noether`) gives `k[y]_{≤m} ⊆ Σ_g g·k[z]_{≤m}`. The cut without Kollár
(Corte.md, audited in round 188) needs the graded form

  `k[y]_{≤m} ⊆ Σ_{(g,δ)} g·k[z]_{≤m-δ}`   (the term is zero when `δ > m`),

which is what makes the matrix of a linear form have weighted degrees (`A192.Weighted`).
`greduce` is round 173's `reduce` keeping the shift; `rel_of_top` extracts the relation
`u^D = Σ_{i<D} u^i a_i`, `a_i ∈ k[z]_{≤D-i}`, from a relation whose coefficient at the pure
power `X_last^D` is nonzero; `gstep` and `gnoether_fin` follow `A173.step`, `A173.noether_fin`.
-/

noncomputable section

namespace A192

open MvPolynomial OAI.NumberTheory.Transcendence.PeriodRelations.Groebner A173

section Graded

variable (k : Type*) [Field k] {B : Type*} [CommRing B] [Algebra k B]

/-- The piece `g · k[z]_{≤ m − δ}` of a graded cover; zero when `δ > m`. -/
def piece {τ : Type*} (z : τ → B) (m : ℕ) (p : B × ℕ) : Submodule k B :=
  if p.2 ≤ m then Submodule.span k {p.1} * productsLe k z (m - p.2) else ⊥

/-- Graded cover: `k[y]_{≤m} ⊆ Σ_{(g,δ) ∈ G} g · k[z]_{≤ m-δ}` for every `m`, with each
generator `g ∈ k[y]_{≤δ}`. -/
def GCover {ι τ : Type*} (y : ι → B) (z : τ → B) : Prop :=
  ∃ G : Finset (B × ℕ), (∀ p ∈ G, p.1 ∈ productsLe k y p.2) ∧
    ∀ m, productsLe k y m ≤ ⨆ p ∈ G, piece k z m p

variable {k}

lemma piece_le {τ : Type*} (z : τ → B) (m : ℕ) (p : B × ℕ) :
    piece k z m p ≤ Submodule.span k {p.1} * productsLe k z m := by
  unfold piece
  split_ifs
  · exact mul_le_mul' le_rfl (productsLe_mono z (Nat.sub_le _ _))
  · exact bot_le

lemma piece_mul_le {τ : Type*} (z : τ → B) (n c : ℕ) (p : B × ℕ) :
    piece k z n p * productsLe k z c ≤ piece k z (n + c) p := by
  unfold piece
  split_ifs with h1 h2
  · rw [mul_assoc, A173.productsLe_eq, A173.productsLe_eq, A173.productsLe_eq, ← pow_add,
      show n - p.2 + c = n + c - p.2 by omega]
  · omega
  · simp
  · simp

lemma iSup_piece_mul_le {τ : Type*} (z : τ → B) (G : Finset (B × ℕ)) (n c : ℕ) :
    (⨆ p ∈ G, piece k z n p) * productsLe k z c ≤ ⨆ p ∈ G, piece k z (n + c) p := by
  rw [Submodule.iSup_mul]
  refine iSup_le fun p => ?_
  rw [Submodule.iSup_mul]
  exact iSup_le fun hp => le_iSup₂_of_le p hp (piece_mul_le z n c p)

lemma GCover.refl {ι : Type*} (y : ι → B) : GCover k y y :=
  ⟨{(1, 0)}, fun p hp => by rw [Finset.mem_singleton.mp hp]; exact one_productsLe k y 0,
    fun m => by
    refine le_iSup₂_of_le (1, 0) (Finset.mem_singleton_self _) ?_
    simp only [piece, zero_le, ite_true, Nat.sub_zero]
    rw [← Submodule.one_eq_span, one_mul]⟩

lemma GCover.cover {ι τ : Type*} {y : ι → B} {z : τ → B} (h : GCover k y z) :
    ∃ G : Finset B, ∀ m, productsLe k y m ≤ ⨆ g ∈ G, Submodule.span k {g} * productsLe k z m := by
  classical
  obtain ⟨G, -, hG⟩ := h
  refine ⟨G.image Prod.fst, fun m => (hG m).trans (iSup₂_le fun p hp => ?_)⟩
  exact (piece_le z m p).trans (le_iSup₂_of_le p.1 (Finset.mem_image_of_mem _ hp) le_rfl)

lemma productsLe_le_of_gen_le {τ τ' : Type*} {z : τ → B} {z' : τ' → B}
    (h : gen (k := k) z ≤ gen (k := k) z') (m : ℕ) : productsLe k z m ≤ productsLe k z' m := by
  rw [A173.productsLe_eq, A173.productsLe_eq]
  exact pow_le_pow_left' h m

lemma GCover.trans {ι τ υ : Type*} {y : ι → B} {z : τ → B} {w : υ → B}
    (h1 : GCover k y z) (h2 : GCover k z w) (hzy : gen (k := k) z ≤ gen (k := k) y) :
    GCover k y w := by
  classical
  obtain ⟨G, hG0, hG⟩ := h1
  obtain ⟨H, hH0, hH⟩ := h2
  refine ⟨(G ×ˢ H).image (fun pq => (pq.1.1 * pq.2.1, pq.1.2 + pq.2.2)), ?_,
    fun m => (hG m).trans (iSup₂_le fun p hp => ?_)⟩
  · intro x hx
    obtain ⟨⟨p, q⟩, hpq, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hp, hq⟩ := Finset.mem_product.mp hpq
    have h2 := productsLe_le_of_gen_le hzy q.2 (hH0 q hq)
    have := Submodule.mul_mem_mul (hG0 p hp) h2
    rwa [A173.productsLe_eq, A173.productsLe_eq, ← pow_add, ← A173.productsLe_eq] at this
  unfold piece
  split_ifs with h
  · refine (mul_le_mul' le_rfl (hH (m - p.2))).trans ?_
    rw [Submodule.mul_iSup]
    refine iSup_le fun q => ?_
    rw [Submodule.mul_iSup]
    refine iSup_le fun hq => ?_
    refine le_iSup₂_of_le (p.1 * q.1, p.2 + q.2)
      (Finset.mem_image.mpr ⟨(p, q), Finset.mem_product.mpr ⟨hp, hq⟩, rfl⟩) ?_
    unfold piece
    split_ifs with h' h''
    · rw [← mul_assoc, Submodule.span_mul_span, Set.singleton_mul_singleton,
        show m - p.2 - q.2 = m - (p.2 + q.2) by omega]
    · exfalso; exact h'' (by omega)
    · simp
    · simp
  · exact bot_le

lemma GCover.mono_right {ι τ τ' : Type*} {y : ι → B} {z : τ → B} {z' : τ' → B}
    (h : GCover k y z) (hz : gen (k := k) z ≤ gen (k := k) z') : GCover k y z' := by
  obtain ⟨G, hG0, hG⟩ := h
  refine ⟨G, hG0, fun m => (hG m).trans (iSup₂_le fun p hp => le_iSup₂_of_le p hp ?_)⟩
  unfold piece
  split_ifs
  · exact mul_le_mul' le_rfl (productsLe_le_of_gen_le hz _)
  · exact le_rfl

lemma GCover.congr_left {ι ι' τ : Type*} {y : ι → B} {y' : ι' → B} {z : τ → B}
    (h : GCover k y z) (hy : gen (k := k) y' = gen (k := k) y) : GCover k y' z := by
  obtain ⟨G, hG0, hG⟩ := h
  exact ⟨G, fun p hp => productsLe_le_of_gen_le hy.ge _ (hG0 p hp),
    fun m => (productsLe_le_of_gen_le hy.le m).trans (hG m)⟩

lemma gen_map {B' : Type*} [CommRing B'] [Algebra k B'] (f : B →ₐ[k] B') {τ : Type*}
    (z : τ → B) : (gen (k := k) z).map f.toLinearMap = gen (k := k) (f ∘ z) := by
  rw [gen, gen, Submodule.map_span, Set.image_insert_eq, ← Set.range_comp]
  simp

lemma productsLe_map {B' : Type*} [CommRing B'] [Algebra k B'] (f : B →ₐ[k] B') {τ : Type*}
    (z : τ → B) (m : ℕ) : (productsLe k z m).map f.toLinearMap = productsLe k (f ∘ z) m := by
  rw [A173.productsLe_eq, A173.productsLe_eq, ← gen_map f z, Submodule.map_pow]

lemma GCover.map {B' : Type*} [CommRing B'] [Algebra k B'] (f : B →ₐ[k] B') {ι τ : Type*}
    {y : ι → B} {z : τ → B} (h : GCover k y z) : GCover k (f ∘ y) (f ∘ z) := by
  classical
  obtain ⟨G, hG0, hG⟩ := h
  refine ⟨G.image (fun p => (f p.1, p.2)), ?_, fun m => ?_⟩
  · intro x hx
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
    rw [← productsLe_map f y]
    exact Submodule.mem_map_of_mem (hG0 p hp)
  rw [← productsLe_map f y m]
  refine (Submodule.map_mono (hG m)).trans ?_
  rw [Submodule.map_iSup]
  refine iSup_le fun p => ?_
  rw [Submodule.map_iSup]
  refine iSup_le fun hp => le_iSup₂_of_le (f p.1, p.2) (Finset.mem_image_of_mem _ hp) ?_
  unfold piece
  split_ifs
  · rw [Submodule.map_mul, Submodule.map_span, Set.image_singleton, productsLe_map]
    rfl
  · simp

/-- Graded form of `A173.reduce`. -/
lemma greduce {τ τ' : Type*} (z : τ → B) (u : B) (D : ℕ) (a : ℕ → B)
    (ha : ∀ i < D, a i ∈ productsLe k z (D - i))
    (hrel : u ^ D = ∑ i ∈ Finset.range D, u ^ i * a i)
    (y : τ' → B) (hy : ∀ i, y i ∈ gen (k := k) z ⊔ Submodule.span k {u})
    (hu : u ∈ gen (k := k) y) : GCover k y z := by
  classical
  set G : Finset (B × ℕ) := (Finset.range D).image (fun j => (u ^ j, j)) with hG
  set W : ℕ → Submodule k B := fun J => ⨆ p ∈ G, piece k z J p with hW
  have hA : ∀ J, u ^ J ∈ W J := by
    intro J
    induction J using Nat.strong_induction_on with
    | _ J ih =>
      by_cases hJ : J < D
      · refine Submodule.mem_iSup_of_mem (u ^ J, J) (Submodule.mem_iSup_of_mem
          (Finset.mem_image.mpr ⟨J, Finset.mem_range.mpr hJ, rfl⟩) ?_)
        simp only [piece, le_refl, ite_true, Nat.sub_self]
        have := Submodule.mul_mem_mul (Submodule.mem_span_singleton_self (u ^ J))
          (one_productsLe k z 0)
        rwa [mul_one] at this
      · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp hJ)
        rw [pow_add, hrel, Finset.sum_mul]
        refine Submodule.sum_mem _ fun i hi => ?_
        have hi' := Finset.mem_range.mp hi
        rw [show u ^ i * a i * u ^ t = u ^ (t + i) * a i by ring]
        have := iSup_piece_mul_le z G (t + i) (D - i)
          (Submodule.mul_mem_mul (ih (t + i) (by omega)) (ha i hi'))
        rwa [show t + i + (D - i) = D + t by omega] at this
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
  refine ⟨G, ?_, fun m => ?_⟩
  · intro p hp
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hp
    rw [A173.productsLe_eq]
    exact Submodule.pow_mem_pow _ hu j
  rw [A173.productsLe_eq]
  refine (hB m).trans (iSup_le fun j => ?_)
  have hj : Submodule.span k {u} ^ (j : ℕ) ≤ W j :=
    (span_singleton_pow_le u j).trans
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (hA j)))
  calc Submodule.span k {u} ^ (j : ℕ) * gen (k := k) z ^ (m - j)
      ≤ W j * productsLe k z (m - j) := mul_le_mul' hj le_rfl
    _ ≤ W (j + (m - j)) := iSup_piece_mul_le z G j (m - j)
    _ = W m := by rw [show (j : ℕ) + (m - j) = m by omega]

/-- A relation `g(v) = 0` of total degree `≤ D` with nonzero coefficient at `X_last^D` gives
`u^D = Σ_{i<D} u^i a_i`, `a_i ∈ k[z]_{≤ D-i}`, for `u = v_last`, `z = v ∘ castSucc`
(the core of `A173.step`). -/
lemma rel_of_top {n : ℕ} (v : Fin (n + 1) → B) (g : MvPolynomial (Fin (n + 1)) k)
    (hg0 : aeval v g = 0) (D : ℕ) (hgdeg : g.totalDegree ≤ D)
    (hc0 : AddMonoidAlgebra.coeff g (Finsupp.single (Fin.last n) D) ≠ 0) :
    ∃ a : ℕ → B, (∀ i < D, a i ∈ productsLe k (fun i : Fin n => v (Fin.castSucc i)) (D - i)) ∧
      v (Fin.last n) ^ D = ∑ i ∈ Finset.range D, v (Fin.last n) ^ i * a i := by
  classical
  set u := v (Fin.last n) with hu
  set z : Fin n → B := fun i => v (Fin.castSucc i) with hzdef
  set β₀ : Fin (n + 1) →₀ ℕ := Finsupp.single (Fin.last n) D with hβ₀
  set c := AddMonoidAlgebra.coeff g β₀ with hc
  set Z : (Fin (n + 1) →₀ ℕ) → B := fun β => ∏ i : Fin n, z i ^ β (Fin.castSucc i) with hZ
  have hmono : ∀ β : Fin (n + 1) →₀ ℕ,
      (β.prod fun i e => v i ^ e) = Z β * u ^ β (Fin.last n) := by
    intro β
    rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_castSucc]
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
  refine ⟨a, ?_, ?_⟩
  · intro i _
    refine Submodule.neg_mem _ (Submodule.smul_mem _ _ (Submodule.sum_mem _ fun β hβ => ?_))
    obtain ⟨hβE, hβi⟩ := Finset.mem_filter.mp hβ
    have := hZmem β (Finset.mem_of_mem_erase hβE)
    rw [hβi] at this
    exact Submodule.smul_mem _ _ this
  · have h := hg0
    rw [hexp, hfib] at h
    have h2 : c • u ^ D = -∑ i ∈ Finset.range D, u ^ i *
        ∑ β ∈ E with β (Fin.last n) = i, AddMonoidAlgebra.coeff g β • Z β :=
      eq_neg_of_add_eq_zero_left h
    calc u ^ D = c⁻¹ • (c • u ^ D) := by rw [smul_smul, inv_mul_cancel₀ hc0, one_smul]
      _ = _ := by
        rw [h2, smul_neg, Finset.smul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hadef, mul_neg, mul_smul_comm]

/-- Graded elimination step, with the explicit linear change of `A173.step`. -/
theorem gstep [Infinite k] {n : ℕ} (y : Fin (n + 1) → B) (hy : ¬ AlgebraicIndependent k y) :
    ∃ (w : Fin (n + 1) → k), w (Fin.last n) ≠ 0 ∧
      GCover k y (fun i : Fin n => y (Fin.castSucc i) -
        w (Fin.castSucc i) • ((w (Fin.last n))⁻¹ • y (Fin.last n))) := by
  classical
  rw [algebraicIndependent_iff] at hy
  push Not at hy
  obtain ⟨f, hfy, hf0⟩ := hy
  obtain ⟨w, hwl, hw⟩ := exists_point (homogeneousComponent_totalDegree_ne_zero hf0)
  set D := f.totalDegree with hD
  set u : B := (w (Fin.last n))⁻¹ • y (Fin.last n) with hu
  set v : Fin (n + 1) → B := fun i => if i = Fin.last n then u else y i - w i • u with hvdef
  set g := aeval (lin w) f with hgdef
  have hyl : w (Fin.last n) • u = y (Fin.last n) := by
    rw [hu, smul_smul, mul_inv_cancel₀ hwl, one_smul]
  have hvl : v (Fin.last n) = u := by simp [hvdef]
  have hvc : ∀ i : Fin n, v (Fin.castSucc i) = y (Fin.castSucc i) - w (Fin.castSucc i) • u :=
    fun i => by simp only [hvdef, Fin.castSucc_ne_last, ite_false]
  have hv : ∀ i, aeval v (lin w i) = y i := by
    intro i
    unfold lin
    by_cases hi : i = Fin.last n
    · rw [if_pos hi, map_mul, aeval_C, aeval_X, hi, hvl, ← Algebra.smul_def, hyl]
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
  have hc0 : AddMonoidAlgebra.coeff g (Finsupp.single (Fin.last n) D) ≠ 0 :=
    coeff_lin_ne_zero w hw
  obtain ⟨a, ha, hrel⟩ := rel_of_top v g hg0 D hgdeg hc0
  refine ⟨w, hwl, ?_⟩
  have hz : (fun i : Fin n => v (Fin.castSucc i)) = fun i : Fin n => y (Fin.castSucc i) -
      w (Fin.castSucc i) • ((w (Fin.last n))⁻¹ • y (Fin.last n)) := funext hvc
  rw [hvl] at hrel
  have := greduce (fun i : Fin n => v (Fin.castSucc i)) u D a ha hrel y ?_
    (Submodule.smul_mem _ _ (mem_gen y _))
  · rwa [hz] at this
  · intro i
    induction i using Fin.lastCases with
    | last =>
      rw [← hyl]
      exact Submodule.mem_sup_right (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self u))
    | cast i =>
      have : y (Fin.castSucc i) = v (Fin.castSucc i) + w (Fin.castSucc i) • u := by
        rw [hvc]; abel
      rw [this]
      exact Submodule.add_mem _ (Submodule.mem_sup_left (mem_gen _ i))
        (Submodule.mem_sup_right (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self u)))

/-- Graded linear Noether normalization (indexing by `Fin n`). -/
theorem gnoether_fin [Infinite k] [Nontrivial B] : ∀ (n : ℕ) (y : Fin n → B), ∃ (e : ℕ) (z : Fin e → B),
    AlgebraicIndependent k z ∧ (∀ i, z i ∈ Submodule.span k (Set.range y)) ∧ GCover k y z := by
  intro n
  induction n with
  | zero =>
    intro y
    exact ⟨0, y, algebraicIndependent_empty_type, fun i => Submodule.subset_span ⟨i, rfl⟩,
      GCover.refl y⟩
  | succ n ih =>
    intro y
    by_cases hy : AlgebraicIndependent k y
    · exact ⟨n + 1, y, hy, fun i => Submodule.subset_span ⟨i, rfl⟩, GCover.refl y⟩
    · obtain ⟨w, -, hG⟩ := gstep y hy
      obtain ⟨e, z, hz, hzs, hG'⟩ := ih _
      have hspan : ∀ j : Fin n, y (Fin.castSucc j) - w (Fin.castSucc j) •
          ((w (Fin.last n))⁻¹ • y (Fin.last n)) ∈ Submodule.span k (Set.range y) := fun j =>
        Submodule.sub_mem _ (Submodule.subset_span ⟨_, rfl⟩)
          (Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)))
      refine ⟨e, z, hz, fun i => ?_, hG.trans hG' ?_⟩
      · refine Submodule.span_le.mpr ?_ (hzs i)
        rintro _ ⟨j, rfl⟩
        exact hspan j
      · refine Submodule.span_le.mpr ?_
        rintro _ (rfl | ⟨j, rfl⟩)
        · exact one_mem_gen y
        · exact (Submodule.span_mono (Set.subset_insert _ _)) (hspan j)

/-- Graded linear Noether normalization. -/
theorem gnoether [Infinite k] [Nontrivial B] {σ : Type*} [Fintype σ] (y : σ → B) : ∃ (e : ℕ) (z : Fin e → B),
    AlgebraicIndependent k z ∧ (∀ i, z i ∈ Submodule.span k (Set.range y)) ∧ GCover k y z := by
  set eqv := Fintype.equivFin σ
  have hr : Set.range (y ∘ eqv.symm) = Set.range y := eqv.symm.surjective.range_comp y
  obtain ⟨e, z, hz, hzs, hG⟩ := gnoether_fin (k := k) _ (y ∘ eqv.symm)
  refine ⟨e, z, hz, fun i => hr ▸ hzs i, hG.congr_left ?_⟩
  rw [gen, gen, hr]

end Graded

end A192
