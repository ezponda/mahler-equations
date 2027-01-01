import CandidateII.Zeros.ValueTransport

/-!
# Independence at a point and the rows of the transport matrix (Article II, Section 6)

Let `x` be a point and `H` a depth with `Bound a H` (Theorem 6.1).

* `values_iff`: under deep independence for values, the family `F(x^n)`, `n ≥ 1`, `(n,q) = 1`, is algebraically
  independent exactly when the rows of `T_H(x)` with labels prime to `q` are linearly independent.
* `jets_iff`: under deep independence for all orders the same condition decides the independence of the whole
  family `(θ^j F)(x^n)`. The constant coefficient matrix occurs on each diagonal block of the transport of the
  jets, so full row rank for values implies full row rank for every jet cutoff (proof of Proposition 6.5).
* `values_of_level`, `jets_of_level`: the same with independence known only at one level `h`.
-/

set_option autoImplicit false

noncomputable section
namespace CandidateII.Zeros

open II105 II106 II107 II195 II222 II228 II229 II230 Finset Filter
open scoped Classical

/-- The rows of `T_h(x)` with labels prime to `q` are linearly independent: no nonzero finitely supported row
with such labels is killed. -/
def FullRowRank {K : Type} [Field K] {q m M : ℕ} (a : Alphabet K q m M) (x : K) (h : ℕ) : Prop :=
  ∀ u : ℕ →₀ K, ValidRow q u → transportMap a x h u = 0 → u = 0

section Rank
variable {K : Type} [Field K] {q m M : ℕ} (a : Alphabet K q m M) (x : K)

theorem fullRowRank_stable [Algebra K ℂ] {x : K} (hx : disk x) {H : ℕ} (bound : Bound a H) {h : ℕ}
    (hh : H ≤ h) : FullRowRank a x h ↔ FullRowRank a x H :=
  forall_congr' fun _ => forall_congr' fun hu =>
    imp_congr (transportMap_stable a x hx bound hu hh) Iff.rfl

/-- The row of a label as a row indexed by the labels prime to `q`. -/
def labelRow (h : ℕ) (n : Lab q) : Lab q →₀ K :=
  (transportRow a x h n.val).subtypeDomain (fun k => 0 < k ∧ k.Coprime q)

theorem labelRow_apply (h : ℕ) (n k : Lab q) :
    labelRow a x h n k = if n.val ∣ k.val then (merged a h (k.val / n.val)).eval (x ^ n.val) else 0 := by
  rw [labelRow, Finsupp.subtypeDomain_apply, transportRow_apply a x h n.property.1]

/-- Full row rank in the form of linear independence. -/
theorem fullRowRank_iff_linearIndependent (h : ℕ) :
    FullRowRank a x h ↔ LinearIndependent K (labelRow a x h) := by
  have valid (c : Lab q →₀ K) : ValidRow q (c.mapDomain Subtype.val) := by
    intro n hn
    obtain ⟨k, -, rfl⟩ := mem_image.mp (Finsupp.mapDomain_support hn)
    exact k.property
  have key (c : Lab q →₀ K) : (transportMap a x h (c.mapDomain Subtype.val)).subtypeDomain
      (fun k => 0 < k ∧ k.Coprime q) = Finsupp.linearCombination K (labelRow a x h) c := by
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add c d hc hd => rw [Finsupp.mapDomain_add, map_add, map_add, ← hc, ← hd, Finsupp.subtypeDomain_add]
    | single n y =>
      rw [Finsupp.mapDomain_single, transportMap_single, Finsupp.linearCombination_single]
      ext k
      simp [labelRow]
  have zero (v : ℕ →₀ K) (hv : ValidRow q v)
      (z : v.subtypeDomain (fun k => 0 < k ∧ k.Coprime q) = 0) : v = 0 := by
    ext n
    by_contra hn
    have hp := hv n (Finsupp.mem_support_iff.mpr hn)
    exact hn (DFunLike.congr_fun z ⟨n, hp⟩)
  constructor
  · intro full
    rw [linearIndependent_iff]
    intro c hc
    have h1 := full _ (valid c) (zero _ (validRow_transport a x h (valid c)) (by rw [key, hc]))
    exact Finsupp.mapDomain_injective Subtype.val_injective (h1.trans Finsupp.mapDomain_zero.symm)
  · intro li u hu hz
    let c : Lab q →₀ K := u.subtypeDomain (fun k => 0 < k ∧ k.Coprime q)
    have hc : c.mapDomain Subtype.val = u := by
      ext n
      by_cases hn : 0 < n ∧ n.Coprime q
      · exact Finsupp.mapDomain_apply_of_injective Subtype.val_injective c (⟨n, hn⟩ : Lab q)
      · rw [Finsupp.mapDomain_of_notMem_range _ _ (by rintro ⟨k, rfl⟩; exact hn k.property)]
        by_contra h0
        exact hn (hu n (Finsupp.mem_support_iff.mpr (Ne.symm h0)))
    have h1 := (linearIndependent_iff.mp li) c (by rw [← key, hc, hz, Finsupp.subtypeDomain_zero])
    rw [← hc, h1, Finsupp.mapDomain_zero]

end Rank

section Values
variable {K : Type} [Field K] [CharZero K] [Algebra K ℂ] [IsAlgClosed K] {q m M : ℕ}
  (e : Equation K q m M) {x : K}

/-- `value_formula` as an affine row over the labels prime to `q`. -/
theorem value_row (hx : disk x) (h : ℕ)
    (ai : AlgebraicIndependent K (fun k : Lab q => jets e.f (x ^ (q ^ h * k.val)) 0)) (n : Lab q) :
    jets e.f (x ^ n.val) 0 = rowValue (offsetAt e (x ^ n.val) h, labelRow e.a x h n)
      (fun k : Lab q => jets e.f (x ^ (q ^ h * k.val)) 0) := by
  rw [value_formula e hx h ai n, rowValue]
  congr 1
  let T : Finset (Lab q) := (merged e.a h).support.attach.image (fun b =>
    ⟨n.val * b.val, Nat.mul_pos n.property.1 (II229.valid e.a h b.val b.property).1,
      n.property.2.mul_left (II229.valid e.a h b.val b.property).2.1⟩)
  have hT : (labelRow e.a x h n).support ⊆ T := by
    intro k hk
    rw [Finsupp.mem_support_iff, labelRow_apply] at hk
    split at hk
    · next hd =>
      obtain ⟨b, hb⟩ := hd
      rw [hb, Nat.mul_div_cancel_left b n.property.1] at hk
      have hb' : b ∈ (merged e.a h).support :=
        Finsupp.mem_support_iff.mpr (fun z => hk (by rw [z, Polynomial.eval_zero]))
      exact mem_image.mpr ⟨⟨b, hb'⟩, mem_attach _ _, Subtype.ext hb.symm⟩
    · exact absurd rfl hk
  rw [Finsupp.sum_of_support_subset _ hT _ (fun _ _ => by simp), sum_image, ← sum_attach]
  · refine sum_congr rfl (fun b _ => ?_)
    rw [labelRow_apply]
    simp only
    rw [ite_eq_left (dvd_mul_right _ _), Nat.mul_div_cancel_left _ n.property.1]
  · intro b _ c _ hbc
    have := congrArg Subtype.val hbc
    exact Subtype.ext (Nat.eq_of_mul_eq_mul_left n.property.1 this)

/-- Independence of the values at the level `h` and full row rank of `T_h(x)` give independence at `x`. -/
theorem values_of_level (hx : disk x) (h : ℕ)
    (ai : AlgebraicIndependent K (fun k : Lab q => jets e.f (x ^ (q ^ h * k.val)) 0))
    (full : FullRowRank e.a x h) :
    AlgebraicIndependent K (fun n : Lab q => jets e.f (x ^ n.val) 0) := by
  have key := II197.affine (fun n : Lab q => (offsetAt e (x ^ n.val) h, labelRow e.a x h n))
    ((fullRowRank_iff_linearIndependent e.a x h).mp full) _ ai
  exact (funext (value_row e hx h ai)).symm ▸ key

/-- A nonzero row killed by `T_h(x)` gives an affine relation between the values at `x`. -/
theorem fullRowRank_of_values (hx : disk x) (h : ℕ)
    (ai : AlgebraicIndependent K (fun k : Lab q => jets e.f (x ^ (q ^ h * k.val)) 0))
    (ind : AlgebraicIndependent K (fun n : Lab q => jets e.f (x ^ n.val) 0)) : FullRowRank e.a x h := by
  rw [fullRowRank_iff_linearIndependent, linearIndependent_iff]
  intro c hc
  refine affine_relation_trivial ind c (∑ n ∈ c.support, c n * offsetAt e (x ^ n.val) h) ?_
  have e1 (n : Lab q) : algebraMap K ℂ (c n) * jets e.f (x ^ n.val) 0 =
      rowValue (c n • (offsetAt e (x ^ n.val) h, labelRow e.a x h n) : AffineRow K (Lab q))
        (fun k : Lab q => jets e.f (x ^ (q ^ h * k.val)) 0) := by
    rw [scalar_row, ← value_row e hx h ai n]
  simp only [e1]
  rw [← sum_rows]
  have e2 : (∑ n ∈ c.support, c n • (offsetAt e (x ^ n.val) h, labelRow e.a x h n) :
      AffineRow K (Lab q)) = (∑ n ∈ c.support, c n * offsetAt e (x ^ n.val) h, 0) := by
    refine Prod.ext ?_ ?_
    · simp [Prod.fst_sum]
    · rw [Prod.snd_sum]
      simpa [Finsupp.linearCombination_apply, Finsupp.sum] using hc
  rw [e2, rowValue, Finsupp.sum_zero_index, add_zero]

/-- **Independence of the values at a point.** Under deep independence for values and at a depth `H` as in
Theorem 6.1, the values `F(x^n)`, `n ≥ 1`, `(n,q) = 1`, are algebraically independent exactly when `T_H(x)` has full
row rank. -/
theorem values_iff (deep : DeepValues e) {H : ℕ} (bound : Bound e.a H) (hx : disk x) :
    AlgebraicIndependent K (fun n : Lab q => jets e.f (x ^ n.val) 0) ↔ FullRowRank e.a x H := by
  obtain ⟨h, hh, ai⟩ := ((eventually_ge_atTop H).and (deep x hx)).exists
  rw [← fullRowRank_stable e.a hx bound hh]
  exact ⟨fullRowRank_of_values e hx h ai, values_of_level e hx h ai⟩

end Values

section Jets
variable {K : Type} [Field K] [CharZero K] [Algebra K ℂ] [IsAlgClosed K] {q m M : ℕ}
  (e : Equation K q m M) {x : K}

/-- Multiplication of the label of an observation by `n`. -/
def scaleObs (n : Lab q) (z : Obs q) : Obs q := (dest n z.1, z.2)

theorem scaleObs_injective (n : Lab q) : Function.Injective (scaleObs n) := by
  intro z w h
  have h1 := congrArg (fun u : Obs q => u.1.val) h
  have h2 := congrArg (fun u : Obs q => u.2) h
  exact Prod.ext (Subtype.ext (Nat.eq_of_mul_eq_mul_left n.property.1 h1)) h2

/-- The row of the observation `(n,j)` at the depth `h`: the linear part of the transport of
`(θ^j F)(x^n)`. -/
def jetRow (a : Alphabet K q m M) (x : K) (h : ℕ) (z : Obs q) : Obs q →₀ K :=
  (II230.R a (x ^ z.1.val) 0 h z.2).2.mapDomain (scaleObs z.1)

omit [CharZero K] [Algebra K ℂ] [IsAlgClosed K] in
/-- The entries of the completed row (`II230.entry`, for a field without a map to `ℂ`). -/
theorem completed_entry (a : Alphabet K q m M) (x t : K) (h j : ℕ) (d : Lab q) (i : ℕ) :
    (II230.R a x t h j).2 (d, i) = if d.val ∈ (merged a h).support ∧ i ≤ j then
      II222.coeff (merged a h d.val) x (q ^ h * d.val) j i else 0 := by
  have E (n : ℕ) (hn : n ∈ (merged a h).support) : II230.label q n = d ↔ n = d.val := by
    obtain ⟨p, c, -⟩ := II229.valid a h n hn
    rw [II230.label, dite_eq_left ⟨p, c⟩, ← Subtype.val_inj]
  have F : (II230.R a x t h j).2 (d, i) = ∑ n ∈ (merged a h).support, ∑ k ∈ range (j + 1),
      if n = d.val ∧ k = i then II222.coeff (merged a h n) x (q ^ h * n) j k else 0 := by
    simp only [II230.R, coordinate, Prod.snd_add, Prod.snd_sum, Prod.smul_snd, zero_add, Finsupp.finsetSum_apply,
      Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, Prod.mk.injEq]
    exact sum_congr rfl (fun n hn => sum_congr rfl (fun k _ => if_congr (by rw [E n hn]) rfl rfl))
  rw [F]
  simp [ite_and]

omit [CharZero K] [Algebra K ℂ] [IsAlgClosed K] in
/-- The entries of the row: `[nd = k, i ≤ j] · (j choose i) (q^h d)^i (θ^{j-i} P_d)(x^n)`. -/
theorem jetRow_apply (a : Alphabet K q m M) (x : K) (h : ℕ) (z : Obs q) (k : Lab q) (i : ℕ) :
    jetRow a x h z (k, i) = if z.1.val ∣ k.val ∧ i ≤ z.2 then
      II222.coeff (merged a h (k.val / z.1.val)) (x ^ z.1.val) (q ^ h * (k.val / z.1.val)) z.2 i else 0 := by
  obtain ⟨n, j⟩ := z
  by_cases hd : n.val ∣ k.val
  · obtain ⟨b, hb⟩ := hd
    have hb0 : 0 < b := Nat.pos_of_ne_zero (by
      rintro rfl
      rw [mul_zero] at hb
      exact k.property.1.ne' hb)
    have hbq : b.Coprime q := Nat.Coprime.coprime_dvd_left ⟨n.val, by rw [hb, mul_comm]⟩ k.property.2
    have hk : (k, i) = scaleObs n ((⟨b, hb0, hbq⟩ : Lab q), i) :=
      Prod.ext (Subtype.ext hb) rfl
    rw [jetRow, hk, Finsupp.mapDomain_apply_of_injective (scaleObs_injective n), completed_entry]
    dsimp only
    rw [hb, Nat.mul_div_cancel_left b n.property.1]
    by_cases hs : b ∈ (merged a h).support
    · simp [hs]
    · have z0 : merged a h b = 0 := Finsupp.notMem_support_iff.mp hs
      have ez (r : ℕ) : euler^[r] (0 : Polynomial K) = 0 := by
        induction r with
        | zero => rfl
        | succ r ih => rw [Function.iterate_succ_apply', ih]; simp [euler]
      simp [z0, II222.coeff, ez]
  · rw [jetRow, Finsupp.mapDomain_of_notMem_range, ite_eq_right (fun h => hd h.1)]
    rintro ⟨w, hw⟩
    exact hd ⟨w.1.val, (congrArg (fun u : Obs q => u.1.val) hw).symm⟩

/-- The observations at `x` in terms of those at the level `h`. -/
theorem jet_row (hx : disk x) (h : ℕ)
    (ai : AlgebraicIndependent K (fun z : Obs q => jets e.f (x ^ (q ^ h * z.1.val)) z.2)) (z : Obs q) :
    jets e.f (x ^ z.1.val) z.2 = rowValue (off e.a e.P (x ^ z.1.val) h z.2, jetRow e.a x h z)
      (fun z : Obs q => jets e.f (x ^ (q ^ h * z.1.val)) z.2) := by
  have pt (w : Obs q) : T e.f (x ^ z.1.val) q h w =
      jets e.f (x ^ (q ^ h * (scaleObs z.1 w).1.val)) (scaleObs z.1 w).2 := by
    simp only [T, scaleObs, dest, ← pow_mul]
    congr 2
    ring
  have ai' : AlgebraicIndependent K (T e.f (x ^ z.1.val) q h) := by
    have := ai.comp (scaleObs z.1) (scaleObs_injective z.1)
    convert this using 1
    funext w
    exact pt w
  have key := evaluate e.a e.P e.f e.b e.eq e.rat e.reg (x ^ z.1.val) (power hx _ z.1.property.1) h z.2 ai'
  rw [key, rowValue, rowValue]
  have e1 (t : K) : (II230.R e.a (x ^ z.1.val) t h z.2).1 = t := by
    simp [II230.R, coordinate, Prod.fst_sum]
  have e2 (t : K) : (II230.R e.a (x ^ z.1.val) t h z.2).2 = (II230.R e.a (x ^ z.1.val) 0 h z.2).2 := by
    simp [II230.R]
  rw [e1, e2, jetRow, Finsupp.sum_mapDomain_index (fun _ => by simp) (fun _ _ _ => by simp [add_mul])]
  simp only [pt]

omit [Algebra K ℂ] [IsAlgClosed K] in
/-- Full row rank for values gives full row rank for the jets of all orders: the coefficients of the greatest order
of a relation form, after a scaling, a relation between the rows of values. -/
theorem jetRow_linearIndependent {a : Alphabet K q m M} {x : K} {h : ℕ} (full : FullRowRank a x h) :
    LinearIndependent K (jetRow a x h) := by
  rw [linearIndependent_iff]
  intro c hc
  by_contra hne
  obtain ⟨z0, hz0, top⟩ :=
    exists_max_image c.support (fun z : Obs q => z.2) (Finsupp.support_nonempty_iff.mpr hne)
  let J := z0.2
  let T : Finset (Lab q) := c.support.image Prod.fst
  have cover : c.support ⊆ T ×ˢ range (J + 1) := fun z hz =>
    mem_product.mpr ⟨mem_image_of_mem _ hz, mem_range.mpr (Nat.lt_succ_of_le (top z hz))⟩
  let w : Lab q →₀ K := Finsupp.onFinset T (fun n => c (n, J) * ((n.val : K) ^ J)⁻¹)
    (fun n hn => mem_image.mpr ⟨(n, J), Finsupp.mem_support_iff.mpr (left_ne_zero_of_mul hn), rfl⟩)
  have hw : w = 0 := by
    apply (linearIndependent_iff.mp ((fullRowRank_iff_linearIndependent a x h).mp full)) w
    ext k
    have hck := DFunLike.congr_fun hc (k, J)
    rw [Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset _ cover
      (fun z t => t • jetRow a x h z) (fun _ _ => zero_smul _ _), sum_product,
      Finsupp.finsetSum_apply, Finsupp.zero_apply] at hck
    rw [Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset (s := T) _
      Finsupp.support_onFinset_subset (fun n t => t • labelRow a x h n) (fun _ _ => zero_smul _ _),
      Finsupp.finsetSum_apply, Finsupp.zero_apply]
    have hq0 : ((q ^ h * k.val : ℕ) : K) ^ J ≠ 0 :=
      pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.mul_pos (pow_pos a.pq h) k.property.1).ne')
    refine (mul_eq_zero.mp ?_).resolve_left hq0
    refine Eq.trans ?_ hck
    rw [mul_sum]
    refine sum_congr rfl (fun n _ => ?_)
    rw [Finsupp.finsetSum_apply, sum_eq_single_of_mem J (by simp)]
    · rw [Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul, labelRow_apply, jetRow_apply]
      by_cases hd : n.val ∣ k.val
      · obtain ⟨d, hdk⟩ := hd
        have n0 : (n.val : K) ≠ 0 := Nat.cast_ne_zero.mpr n.property.1.ne'
        rw [ite_eq_left ⟨d, hdk⟩, ite_eq_left ⟨⟨d, hdk⟩, le_rfl⟩, hdk, Nat.mul_div_cancel_left d n.property.1]
        change ((q ^ h * (n.val * d) : ℕ) : K) ^ J * (c (n, J) * ((n.val : K) ^ J)⁻¹ * _) =
          c (n, J) * ((J.choose J : K) * ((q ^ h * d : ℕ) : K) ^ J *
            (euler^[J - J] (merged a h d)).eval (x ^ n.val))
        rw [Nat.choose_self, Nat.sub_self, Function.iterate_zero, id_eq]
        push_cast
        field_simp
        ring
      · rw [ite_eq_right hd, ite_eq_right (fun hh => hd hh.1), mul_zero, mul_zero, mul_zero]
    · intro j hj hjJ
      have hlt : j < J := lt_of_le_of_ne (Nat.le_of_lt_succ (mem_range.mp hj)) hjJ
      rw [Finsupp.smul_apply, jetRow_apply, ite_eq_right (fun hh => absurd hh.2 (not_le.mpr hlt)), smul_zero]
  have h1 := DFunLike.congr_fun hw z0.1
  change c z0 * ((z0.1.val : K) ^ J)⁻¹ = 0 at h1
  exact Finsupp.mem_support_iff.mp hz0 ((mul_eq_zero.mp h1).resolve_right
    (inv_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.mpr z0.1.property.1.ne'))))

/-- Independence of all orders at the level `h` and full row rank of `T_h(x)` give independence of all orders at
`x`. -/
theorem jets_of_level (hx : disk x) (h : ℕ)
    (ai : AlgebraicIndependent K (fun z : Obs q => jets e.f (x ^ (q ^ h * z.1.val)) z.2))
    (full : FullRowRank e.a x h) :
    AlgebraicIndependent K (fun z : Obs q => jets e.f (x ^ z.1.val) z.2) := by
  have key := II197.affine (fun z : Obs q => (off e.a e.P (x ^ z.1.val) h z.2, jetRow e.a x h z))
    (jetRow_linearIndependent full) _ ai
  exact (funext (jet_row e hx h ai)).symm ▸ key

/-- **Independence at a point, all orders.** Under deep independence for all orders and at a depth `H` as in
Theorem 6.1, the family `(θ^j F)(x^n)`, `j ≥ 0`, `n ≥ 1`, `(n,q) = 1`, is algebraically independent exactly when
`T_H(x)` has full row rank. -/
theorem jets_iff (deep : DeepJets e) {H : ℕ} (bound : Bound e.a H) (hx : disk x) :
    AlgebraicIndependent K (fun z : Obs q => jets e.f (x ^ z.1.val) z.2) ↔ FullRowRank e.a x H := by
  constructor
  · intro ind
    exact (values_iff e deep.values bound hx).mp
      (ind.comp (fun n : Lab q => ((n, 0) : Obs q)) (fun a b hab => congrArg Prod.fst hab))
  · intro full
    obtain ⟨h, hh, ai⟩ := ((eventually_ge_atTop H).and (deep x hx)).exists
    exact jets_of_level e hx h ai ((fullRowRank_stable e.a hx bound hh).mpr full)

end Jets

end CandidateII.Zeros
