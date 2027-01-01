import CandidateII.Zeros.Setting

/-!
# The series `L(x)` of Corollary 6.3 and the recursive bound after Theorem 6.2 (Article II)

* `partial_sums_le`, `hasSum_loss`: the partial sums of `L(x) = ∑_i min_{d ∈ 𝒱} ∑_n ord_{x^{q^i n}} a_d` are at most `deg a_d`
  for every vertex `d`, and the series converges to the number `L` used in `Core/Total226.lean`.
* `corollary_6_3`: Corollary 6.3 with the printed series.
* `prefix_merged`: `P⁺_b(z) = ∑_{d ∈ 𝒜, d ∣ b} a_d(z) P_{b/d}(z^{qd})`.
* `recursive_bound`: `e(x) ≥ min_{d ∈ 𝒜} {ord_x a_d + e(x^{qd})}`, with order infinity for the zero polynomial.
-/

set_option autoImplicit false

noncomputable section
namespace CandidateII.Zeros

open II105 II106 II195 II222 II226 II228 II229 Finset Cardinal
open scoped Classical

/-! ### Corollary 6.3 -/

section Loss
variable {K : Type} [Field K] [CharZero K] [Algebra K ℂ] [IsAlgClosed K] {q : ℕ} (t : System K q) (x : K)

/-- `∑_{n ≥ 1, (n,q) = 1} ord_{x^{q^i n}} a_d`, a finite sum. -/
def levelCost (i : ℕ) (d : Lab q) : ℕ := ∑ᶠ n : Lab q, (t.A d).rootMultiplicity (x ^ (q ^ i * n.val))

theorem levelCost_eq (hx : disk x) (i : ℕ) {d : Lab q} (hd : t.A d ≠ 0) :
    levelCost t x i d = ∑ n ∈ sites t x hx d i, (t.A d).rootMultiplicity (point q x i n) := by
  refine finsum_eq_sum_of_support_subset _ ?_
  intro n hn
  have h := (Polynomial.rootMultiplicity_pos hd).mp (Nat.pos_of_ne_zero hn)
  exact (Set.Finite.mem_toFinset _).mpr (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hd).mpr h))

/-- `min_{d ∈ 𝒱} ∑_n ord_{x^{q^i n}} a_d`, the term of the series `L(x)`. -/
def levelLoss (nv : (vertices t).Nonempty) (i : ℕ) : ℕ := (vertices t).inf' nv (levelCost t x i)

omit [CharZero K] [IsAlgClosed K] in
theorem vertex_ne_zero {d : Lab q} (hd : d ∈ vertices t) : t.A d ≠ 0 := (mem_filter.mp hd).2.2.1

theorem levelLoss_eq (hx : disk x) (nv : (vertices t).Nonempty) (i : ℕ) : levelLoss t x nv i =
    (vertices t).inf' nv (fun d => ∑ n ∈ sites t x hx d i, (t.A d).rootMultiplicity (point q x i n)) :=
  inf'_congr nv rfl (fun _ hd => levelCost_eq t x hx i (vertex_ne_zero t hd))

/-- The partial sums of `L(x)` are at most `deg a_d`, for every vertex `d`. -/
theorem partial_sums_le (hx : disk x) (nv : (vertices t).Nonempty) {d : Lab q} (hd : d ∈ vertices t) (N : ℕ) :
    ∑ i ∈ range N, levelLoss t x nv i ≤ (t.A d).natDegree := by
  refine (sum_le_sum (fun i _ => (inf'_le _ hd).trans (levelCost_eq t x hx i (vertex_ne_zero t hd)).le)).trans ?_
  exact II197.budget (t.A d) (point q x) (inj t.hq x hx) (fun i => sites t x hx d i) N

/-- The series `L(x)` converges, to the supremum of its partial sums. -/
theorem hasSum_loss (hx : disk x) (nv : (vertices t).Nonempty) : HasSum (levelLoss t x nv)
    (sSup (Set.range fun N : ℕ => ∑ i ∈ range N, levelLoss t x nv i)) := by
  have bd : BddAbove (Set.range fun N : ℕ => ∑ i ∈ range N, levelLoss t x nv i) := by
    refine ⟨(t.A nv.choose).natDegree, ?_⟩
    rintro _ ⟨N, rfl⟩
    exact partial_sums_le t x hx nv nv.choose_spec N
  refine hasSum_of_isLUB_of_nonneg _ (fun _ => Nat.zero_le _) ⟨?_, ?_⟩
  · rintro _ ⟨s, rfl⟩
    have sub : s ⊆ range (s.sup id + 1) := fun i hi =>
      mem_range.mpr (Nat.lt_succ_of_le (le_sup (f := id) hi))
    exact (sum_le_sum_of_subset sub).trans (le_csSup bd ⟨_, rfl⟩)
  · intro b hb
    refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨N, rfl⟩
    exact hb ⟨range N, rfl⟩

/-- **Corollary 6.3** (total loss of rank) with the printed series. Let `𝒱` be the vertex letters of the nonzero weights and
`L(x) = ∑_{i ≥ 0} min_{d ∈ 𝒱} ∑_{(n,q)=1} ord_{x^{q^i n}} a_d`. The series converges and `L(x) ≤ deg a_d` for `d ∈ 𝒱`;
deleting at most `L(x)` observations makes the whole countable family independent; and `|u| - trdeg_K K(u) ≤ L(x)` for every
finite list `u` of distinct observations. If some vertex weight has no zero in the punctured disc, the family is
independent at every point. -/
theorem corollary_6_3 (hx : disk x) (nv : (vertices t).Nonempty) :
    Summable (levelLoss t x nv) ∧
    (∀ d ∈ vertices t, ∑' i, levelLoss t x nv i ≤ (t.A d).natDegree) ∧
    (∃ T : Set (Obs q), #(↥(Tᶜ : Set (Obs q))) ≤ ((∑' i, levelLoss t x nv i : ℕ) : Cardinal) ∧
      AlgebraicIndependent K (fun i : T => jets t.f (x ^ i.val.1.val) i.val.2)) ∧
    (∀ (n : ℕ) (u : Fin n ↪ Obs q), (n : Cardinal) ≤ Algebra.trdeg K (IntermediateField.adjoin K
      (Set.range ((fun i : Obs q => jets t.f (x ^ i.1.val) i.2) ∘ u))) +
        ((∑' i, levelLoss t x nv i : ℕ) : Cardinal)) ∧
    ((∃ d ∈ vertices t, ∀ y : K, disk y → (t.A d).eval y ≠ 0) →
      AlgebraicIndependent K (fun i : Obs q => jets t.f (x ^ i.1.val) i.2)) := by
  have hs := hasSum_loss t x hx nv
  have h := II226.loss t x hx nv
  simp only [← levelLoss_eq t x hx nv] at h
  rw [← hs.tsum_eq] at h
  refine ⟨hs.summable, h.1, h.2.1, h.2.2, ?_⟩
  rintro ⟨d, hd, clean⟩
  exact II226.safe t x hx d (mem_filter.mp hd).2 clean

end Loss

/-! ### The recursive bound -/

section Prefix
variable {K : Type} [Field K] {q m M : ℕ} (a : Alphabet K q m M)

/-- Appending a last letter at level `h`. -/
def appendHom (h : ℕ) : PolyRow K →+ PolyRow K :=
  Finsupp.liftAddHom (fun b => ∑ d ∈ a.S, (Finsupp.singleAddHom (b * d)).comp
    (AddMonoidHom.mulRight ((a.A d).comp (Polynomial.X ^ (q ^ h * b)))))

/-- Prefixing a first letter: `P_b(z)` goes to `∑_d a_d(z) P_b(z^{qd})` at `b d`. -/
def prefixHom : PolyRow K →+ PolyRow K :=
  Finsupp.liftAddHom (fun b => ∑ d ∈ a.S, (Finsupp.singleAddHom (b * d)).comp
    ((AddMonoidHom.mulLeft (a.A d)).comp
      (Polynomial.compRingHom (Polynomial.X ^ (q * d))).toAddMonoidHom))

theorem appendHom_single (h b : ℕ) (P : Polynomial K) : appendHom a h (Finsupp.single b P) =
    ∑ d ∈ a.S, Finsupp.single (b * d) (P * (a.A d).comp (Polynomial.X ^ (q ^ h * b))) := by
  simp [appendHom]

theorem prefixHom_single (b : ℕ) (P : Polynomial K) : prefixHom a (Finsupp.single b P) =
    ∑ d ∈ a.S, Finsupp.single (b * d) (a.A d * P.comp (Polynomial.X ^ (q * d))) := by
  simp [prefixHom]

theorem merged_succ (h : ℕ) : merged a (h + 1) = appendHom a h (merged a h) := by
  conv_rhs => rw [← Finsupp.sum_single (merged a h)]
  rw [Finsupp.sum, map_sum, merged, sum_product]
  refine sum_congr rfl (fun b _ => ?_)
  rw [appendHom_single]
  refine sum_congr rfl (fun d _ => ?_)
  rw [II229.product]

theorem append_prefix (h : ℕ) (p : PolyRow K) :
    appendHom a (h + 1) (prefixHom a p) = prefixHom a (appendHom a h p) := by
  induction p using Finsupp.induction_linear with
  | zero => simp
  | add p r hp hr => rw [map_add, map_add, map_add, map_add, hp, hr]
  | single b P =>
    rw [prefixHom_single, appendHom_single, map_sum, map_sum]
    simp only [appendHom_single, prefixHom_single]
    rw [sum_comm]
    refine sum_congr rfl (fun d _ => sum_congr rfl (fun d' _ => ?_))
    rw [Polynomial.mul_comp, Polynomial.comp_assoc, Polynomial.X_pow_comp, ← pow_mul, mul_right_comm b d' d,
      mul_assoc (a.A d')]
    congr 4
    ring

/-- **The prefix formula** of the paragraph "A recursive bound": prefixing each word by its first letter. -/
theorem prefix_merged (h : ℕ) : merged a (h + 1) = prefixHom a (merged a h) := by
  induction h with
  | zero =>
    rw [merged_succ, merged, appendHom_single, prefixHom_single]
    refine sum_congr rfl (fun d _ => ?_)
    simp
  | succ h ih =>
    calc merged a (h + 1 + 1) = appendHom a (h + 1) (merged a (h + 1)) := merged_succ a (h + 1)
      _ = appendHom a (h + 1) (prefixHom a (merged a h)) := congrArg _ ih
      _ = prefixHom a (appendHom a h (merged a h)) := append_prefix a h _
      _ = prefixHom a (merged a (h + 1)) := congrArg _ (merged_succ a h).symm

/-- `P⁺_b(z) = ∑_{d ∈ 𝒜, d ∣ b} a_d(z) P_{b/d}(z^{qd})`, for `b ≥ 1`. -/
theorem prefix_formula (h : ℕ) {b : ℕ} : merged a (h + 1) b =
    ∑ d ∈ a.S, if d ∣ b then a.A d * (merged a h (b / d)).comp (Polynomial.X ^ (q * d)) else 0 := by
  have key (p : PolyRow K) : prefixHom a p b =
      ∑ d ∈ a.S, if d ∣ b then a.A d * (p (b / d)).comp (Polynomial.X ^ (q * d)) else 0 := by
    induction p using Finsupp.induction_linear with
    | zero => simp
    | add p r hp hr =>
      rw [map_add, Finsupp.add_apply, hp, hr, ← Finset.sum_add_distrib]
      refine sum_congr rfl (fun d _ => ?_)
      split
      · rw [Finsupp.add_apply, Polynomial.add_comp, mul_add]
      · rw [add_zero]
    | single c P =>
      rw [prefixHom_single, Finsupp.finsetSum_apply]
      refine sum_congr rfl (fun d hd => ?_)
      have pd : 0 < d := a.pm.trans_le (a.bounds d hd).1
      rw [Finsupp.single_apply, Finsupp.single_apply]
      by_cases hdb : d ∣ b
      · obtain ⟨k, rfl⟩ := hdb
        rw [ite_eq_left (dvd_mul_right d k), Nat.mul_div_cancel_left k pd]
        by_cases hc : c = k
        · rw [ite_eq_left (by rw [hc, mul_comm]), ite_eq_left hc]
        · rw [ite_eq_right (fun e => hc (Nat.eq_of_mul_eq_mul_left pd (by rw [← e, mul_comm]))), ite_eq_right hc,
            Polynomial.zero_comp, mul_zero]
      · rw [ite_eq_right hdb, ite_eq_right (fun e => hdb ⟨c, by rw [← e, mul_comm]⟩)]
  rw [prefix_merged, key]

/-- `min_b ord_x P_b`, over the words of length `h`, with order infinity for the zero polynomial. At a depth `H` as in
Theorem 6.1 it is `e(x)`. -/
def wordOrder (h : ℕ) (x : K) : ℕ∞ := ⨅ b, emultiplicity (Polynomial.X - Polynomial.C x) (merged a h b)

theorem le_wordOrder_iff (h : ℕ) (x : K) (j : ℕ) : (j : ℕ∞) ≤ wordOrder a h x ↔ low x j (merged a h) := by
  rw [wordOrder, le_iInf_iff]
  exact forall_congr' (fun b => pow_dvd_iff_le_emultiplicity.symm)

/-- The least order does not change after the depth `H`. -/
theorem wordOrder_stable [Algebra K ℂ] {x : K} (hx : disk x) {H : ℕ} (bound : Bound a H) {h : ℕ} (hh : H ≤ h) :
    wordOrder a h x = wordOrder a H x := by
  apply le_antisymm <;> refine ENat.forall_natCast_le_iff_le.mp (fun j hj => ?_)
  · rw [le_wordOrder_iff] at hj ⊢
    exact (II229.stable a x hx H bound h hh j).mp hj
  · rw [le_wordOrder_iff] at hj ⊢
    exact (II229.stable a x hx H bound h hh j).mpr hj

/-- `e(x) = ord_x g_H`, where `g_H` is a greatest common divisor of the `P_b`. -/
theorem wordOrder_eq_gcd {H : ℕ} {G : Polynomial K} (hG : G ≠ 0) (gcd : ∀ D, D ∣ G ↔ ∀ n, D ∣ merged a H n) (x : K) :
    wordOrder a H x = (G.rootMultiplicity x : ℕ∞) := by
  apply le_antisymm <;> refine ENat.forall_natCast_le_iff_le.mp (fun j hj => ?_)
  · rw [le_wordOrder_iff] at hj
    exact_mod_cast (Polynomial.le_rootMultiplicity_iff hG).mpr ((gcd _).mpr hj)
  · rw [le_wordOrder_iff]
    exact (gcd _).mp ((Polynomial.le_rootMultiplicity_iff hG).mp (by exact_mod_cast hj))

/-- The substitution `z ↦ z^k` does not lower local orders. -/
theorem emultiplicity_comp_pow (x : K) (k : ℕ) (P : Polynomial K) :
    emultiplicity (Polynomial.X - Polynomial.C (x ^ k)) P ≤
      emultiplicity (Polynomial.X - Polynomial.C x) (P.comp (Polynomial.X ^ k)) := by
  refine ENat.forall_natCast_le_iff_le.mp (fun j hj => ?_)
  rw [← pow_dvd_iff_le_emultiplicity] at hj ⊢
  obtain ⟨R, rfl⟩ := hj
  rw [Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp, map_pow]
  exact (pow_dvd_pow_of_dvd (sub_dvd_pow_sub_pow _ _ _) j).mul_right _

/-- **The recursive bound** (after Theorem 6.2): `e(x) ≥ min_{d ∈ 𝒜} {ord_x a_d + e(x^{qd})}`. -/
theorem recursive_bound [Algebra K ℂ] {x : K} (hx : disk x) {H : ℕ} (bound : Bound a H) :
    ⨅ d ∈ a.S, (emultiplicity (Polynomial.X - Polynomial.C x) (a.A d) + wordOrder a H (x ^ (q * d))) ≤
      wordOrder a H x := by
  rw [← wordOrder_stable a hx bound (Nat.le_succ H)]
  refine le_iInf (fun b => ENat.forall_natCast_le_iff_le.mp (fun j hj => ?_))
  rw [← pow_dvd_iff_le_emultiplicity, Nat.succ_eq_add_one, prefix_formula]
  refine dvd_sum (fun d hd => ?_)
  split
  · rw [pow_dvd_iff_le_emultiplicity, emultiplicity_mul (Polynomial.prime_X_sub_C x)]
    refine hj.trans ((iInf₂_le d hd).trans (add_le_add le_rfl ?_))
    exact (iInf_le _ (b / d)).trans (emultiplicity_comp_pow x (q * d) _)
  · exact dvd_zero _

end Prefix

end CandidateII.Zeros
