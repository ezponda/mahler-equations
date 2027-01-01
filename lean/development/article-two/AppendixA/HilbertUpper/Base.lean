import AppendixA.HilbertUpper.Algebra
import AppendixA.HilbertUpper.Rank

/-!
# Base data for Lemma A.5 (upper bound)

For a prime `X ⊂ k[σ]` of dimension `d` over an infinite field, with `B = k[σ]/X` and `y = coord X`:
linear forms `τ_0, …, τ_{d-1}` in `y` (linear Noether normalization), a finite set `S ⊂ B`
independent over `k[τ]`, a common denominator `Δ ≠ 0` and a shift `c` with
`Δ · k[y]_{≤m} ⊆ Σ_{b∈S} b · k[τ]_{≤m+c}`, and `deg X = #S`.
-/

universe u v

namespace A173

open MvPolynomial A152 A158 A160 A163 OAI.NumberTheory.Transcendence.PeriodRelations.Groebner

section Rhs

variable {k : Type u} [Field k] {R : Type v} [CommRing R] [Algebra k R]

/-- `x ∈ Σ_b b · k[τ]_{≤a}` and `t ∈ k[τ]_{≤c}` give `x t ∈ Σ_b b · k[τ]_{≤a+c}`. -/
lemma rhs_mul {e : ℕ} (τ : Fin e → R) (S : Finset R) {a c : ℕ} {x t : R}
    (hx : x ∈ S.sup fun b => (productsLe k τ a).map (LinearMap.mulLeft k b))
    (ht : t ∈ productsLe k τ c) :
    x * t ∈ S.sup fun b => (productsLe k τ (a + c)).map (LinearMap.mulLeft k b) := by
  have : (S.sup fun b => (productsLe k τ a).map (LinearMap.mulLeft k b)) ≤
      (S.sup fun b => (productsLe k τ (a + c)).map (LinearMap.mulLeft k b)).comap
        (LinearMap.mulRight k t) := by
    refine Finset.sup_le fun b hb => ?_
    rintro _ ⟨s, hs, rfl⟩
    rw [Submodule.mem_comap, LinearMap.mulRight_apply, LinearMap.mulLeft_apply, mul_assoc]
    refine Finset.le_sup (f := fun b => (productsLe k τ (a + c)).map (LinearMap.mulLeft k b))
      hb ⟨s * t, ?_, rfl⟩
    rw [productsLe, pow_add]
    exact Submodule.mul_mem_mul hs ht
  exact this hx

lemma rhs_mono {e : ℕ} (τ : Fin e → R) (S : Finset R) {a c : ℕ} (h : a ≤ c) :
    (S.sup fun b => (productsLe k τ a).map (LinearMap.mulLeft k b)) ≤
      S.sup fun b => (productsLe k τ c).map (LinearMap.mulLeft k b) :=
  Finset.sup_mono_fun fun _ _ => Submodule.map_mono (productsLe_mono τ h)

end Rhs

section Base

variable {k : Type u} [Field k] [Infinite k] {σ : Type v} [Fintype σ]

omit [Infinite k] [Fintype σ] in
lemma mem_productsLe_coord (X : Ideal (MvPolynomial σ k)) (p : MvPolynomial σ k) :
    Ideal.Quotient.mk X p ∈ productsLe k (coord X) p.totalDegree := by
  rw [← aeval_coord_apply]
  exact aeval_productsLe le_rfl _

omit [Infinite k] [Fintype σ] in
lemma span_coord_le (X : Ideal (MvPolynomial σ k)) :
    Submodule.span k (Set.range (coord X)) ≤ productsLe k (coord X) 1 := by
  rw [productsLe_eq, pow_one]
  exact Submodule.span_mono (Set.subset_insert _ _)

/-- mult.tex 243–267, the data behind the upper bound. -/
theorem base (X : Ideal (MvPolynomial σ k)) (hX : X.IsPrime) {d : ℕ} (hd : dim X = d) :
    ∃ (τ : Fin d → MvPolynomial σ k ⧸ X) (S : Finset (MvPolynomial σ k ⧸ X))
      (Δ : MvPolynomial σ k ⧸ X) (c : ℕ),
      (∀ l, τ l ∈ Submodule.span k (Set.range (coord X))) ∧
      IndP (F := k) τ S id ∧ Δ ≠ 0 ∧ (∀ b ∈ S, b ∈ productsLe k (coord X) c) ∧
      (∀ m, (productsLe k (coord X) m).map (LinearMap.mulLeft k Δ) ≤
        S.sup fun b => (productsLe k τ (m + c)).map (LinearMap.mulLeft k b)) ∧
      deg X = S.card ∧ 1 ≤ S.card := by
  classical
  have := hX
  set y := coord X with hy
  obtain ⟨e, τ, hτ, hτs, G, hG⟩ := noether (k := k) y
  -- a maximal independent subset `S ⊆ G`
  obtain ⟨S, hS, hSmax⟩ := (G.powerset.filter fun S => IndP (F := k) τ S id).exists_max_image
    Finset.card ⟨∅, by simp [IndP]⟩
  obtain ⟨hSG, hSind⟩ := Finset.mem_filter.mp hS
  rw [Finset.mem_powerset] at hSG
  have hgen : ∀ g ∈ G, ∃ δg : MvPolynomial (Fin e) k, aeval τ δg ≠ 0 ∧
      ∃ q : (MvPolynomial σ k ⧸ X) → MvPolynomial (Fin e) k,
        aeval τ δg * g = ∑ b ∈ S, aeval τ (q b) * b := by
    intro g hg
    by_cases hgS : g ∈ S
    · refine ⟨1, by simp, fun b => if b = g then 1 else 0, ?_⟩
      simp [hgS]
    · have hnot : ¬ IndP (F := k) τ (insert g S) id := by
        intro hi
        have := hSmax (insert g S) (Finset.mem_filter.mpr
          ⟨Finset.mem_powerset.mpr (Finset.insert_subset hg hSG), hi⟩)
        rw [Finset.card_insert_of_notMem hgS] at this
        omega
      unfold IndP at hnot
      push Not at hnot
      obtain ⟨p, hp, μ, hμ, hpμ⟩ := hnot
      rw [Finset.sum_insert hgS] at hp
      have hpg : p g ≠ 0 := by
        intro hpg
        apply hpμ
        rw [hpg, map_zero, zero_mul, zero_add] at hp
        rcases Finset.mem_insert.mp hμ with rfl | hμS
        · exact hpg
        · exact hSind p hp μ hμS
      refine ⟨p g, fun h0 => hpg (algebraicIndependent_iff.mp hτ (p g) h0), fun b => -p b, ?_⟩
      simp only [id] at hp
      rw [eq_neg_of_add_eq_zero_left hp, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [map_neg]
      ring
  choose! δf hδf qf hqf using hgen
  obtain ⟨Δ, hΔ0, c₁, hΔg⟩ : ∃ Δ : MvPolynomial σ k ⧸ X, Δ ≠ 0 ∧ ∃ c₁ : ℕ, ∀ g ∈ G,
      Δ * g ∈ S.sup fun b => (productsLe k τ c₁).map (LinearMap.mulLeft k b) := by
    refine ⟨∏ g ∈ G, aeval τ (δf g), Finset.prod_ne_zero_iff.mpr fun g hg => hδf g hg,
      (G ×ˢ S).sup fun gb => ((∏ g' ∈ G.erase gb.1, δf g') * qf gb.1 gb.2).totalDegree,
      fun g hg => ?_⟩
    have h1 : (∏ g ∈ G, aeval τ (δf g)) * g =
        ∑ b ∈ S, aeval τ ((∏ g' ∈ G.erase g, δf g') * qf g b) * b := by
      rw [← Finset.mul_prod_erase G _ hg, mul_comm (aeval τ (δf g)), mul_assoc, hqf g hg,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [map_mul, map_prod, mul_assoc]
    rw [h1]
    refine Submodule.sum_mem _ fun b hb => ?_
    have hdeg : ((∏ g' ∈ G.erase g, δf g') * qf g b).totalDegree ≤
        (G ×ˢ S).sup fun gb => ((∏ g' ∈ G.erase gb.1, δf g') * qf gb.1 gb.2).totalDegree :=
      by
        have hm : (g, b) ∈ G ×ˢ S := Finset.mem_product.mpr ⟨hg, hb⟩
        have := Finset.le_sup (f := fun gb : (MvPolynomial σ k ⧸ X) × (MvPolynomial σ k ⧸ X) =>
          ((∏ g' ∈ G.erase gb.1, δf g') * qf gb.1 gb.2).totalDegree) hm
        exact this
    have hmem := aeval_productsLe (K := k) hdeg τ
    exact Finset.le_sup (f := fun b => (productsLe k τ _).map (LinearMap.mulLeft k b)) hb
      ⟨_, hmem, by rw [LinearMap.mulLeft_apply, mul_comm]⟩
  -- degrees of the elements of `S`
  obtain ⟨c₂, hb⟩ : ∃ c₂ : ℕ, ∀ b ∈ S, b ∈ productsLe k y c₂ := by
    choose lift hlift using fun b : MvPolynomial σ k ⧸ X => Ideal.Quotient.mk_surjective b
    refine ⟨S.sup fun b => (lift b).totalDegree, fun b hb => ?_⟩
    have h1 := mem_productsLe_coord X (lift b)
    rw [hlift] at h1
    exact productsLe_mono y (Finset.le_sup (f := fun b => (lift b).totalDegree) hb) h1
  replace hb : ∀ b ∈ S, b ∈ productsLe k y (c₁ + c₂) := fun b hb' =>
    productsLe_mono y (Nat.le_add_left _ _) (hb b hb')
  have hU : ∀ m, (productsLe k y m).map (LinearMap.mulLeft k Δ) ≤
      S.sup fun b => (productsLe k τ (m + (c₁ + c₂))).map (LinearMap.mulLeft k b) := by
    intro m
    rintro _ ⟨x, hx, rfl⟩
    have hle : (⨆ g ∈ G, Submodule.span k {g} * productsLe k τ m) ≤
        (S.sup fun b => (productsLe k τ (m + (c₁ + c₂))).map (LinearMap.mulLeft k b)).comap
          (LinearMap.mulLeft k Δ) := by
      refine iSup₂_le fun g hg => Submodule.mul_le.mpr fun a ha t ht => ?_
      obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp ha
      rw [Submodule.mem_comap, LinearMap.mulLeft_apply, smul_mul_assoc, mul_smul_comm,
        ← mul_assoc]
      refine Submodule.smul_mem _ _ ?_
      exact rhs_mono τ S (by omega) (rhs_mul τ S (hΔg g hg) ht)
    exact hle (hG m hx)
  have hS1 : 1 ≤ S.card := by
    by_contra h0
    have hSe : S = ∅ := Finset.card_eq_zero.mp (by omega)
    have := hU 0 ⟨1, one_productsLe k y 0, rfl⟩
    rw [hSe, Finset.sup_empty, Submodule.mem_bot] at this
    exact hΔ0 (by simpa using this)
  obtain ⟨hdim, hdeg⟩ := rank_deg hX τ (fun i => span_coord_le X (hτs i)) S id hb hSind hΔ0
    hU hS1
  have hed : e = d := by
    rw [Nat.card_eq_fintype_card, Fintype.card_fin] at hdim
    rw [← hdim]
    simp [dimN, hd]
  subst hed
  exact ⟨τ, S, Δ, c₁ + c₂, hτs, hSind, hΔ0, hb, hU, hdeg, hS1⟩

end Base

end A173
