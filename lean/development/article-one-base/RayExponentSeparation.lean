import EvertseRationalDescent

/-! Integer exponential sums on scalar ray orbits. The same rational
subspace theorem that supplies the A.2 windows also separates these sums
from every fixed bounded set of integers. -/
namespace ArticleI.Manuscript
open Finset Filter
open scoped BigOperators

private theorem fixedRayRatio_finite {q r : ℕ} (hr : 0 < r)
    (independent : ∀ m n : ℕ, 0 < m → 0 < n → q ^ m ≠ r ^ n)
    (k l : ℕ → ℕ) (hk : Tendsto k atTop atTop) (hl : Tendsto l atTop atTop)
    {A B : ℤ} (hB : B ≠ 0) :
    {t | A * (q : ℤ) ^ k t = B * (r : ℤ) ^ l t}.Finite := by
  by_contra nf
  have inf : {t | A * (q : ℤ) ^ k t = B * (r : ℤ) ^ l t}.Infinite := nf
  obtain ⟨s, hs⟩ := inf.nonempty
  have later : ∀ᶠ t : ℕ in atTop, k s < k t ∧ l s < l t :=
    (tendsto_atTop.1 hk (k s + 1)).and (tendsto_atTop.1 hl (l s + 1))
  have met : ∃ t, A * (q : ℤ) ^ k t = B * (r : ℤ) ^ l t ∧
      k s < k t ∧ l s < l t := by
    by_contra! h
    apply nf
    apply Set.Finite.subset (eventually_cofinite.mp (by simpa only [Nat.cofinite_eq_atTop,
      not_not] using later) : {t : ℕ | ¬ (k s < k t ∧ l s < l t)}.Finite)
    exact fun t ht both => (not_le_of_gt both.2) (h t ht both.1)
  obtain ⟨t, ht, kt, lt⟩ := met
  change A * (q : ℤ) ^ k s = B * (r : ℤ) ^ l s at hs
  have ksplit : k t = k s + (k t - k s) := by omega
  have lsplit : l t = l s + (l t - l s) := by omega
  rw [ksplit, lsplit, pow_add, pow_add, ← mul_assoc, ← mul_assoc, hs] at ht
  have cne : B * (r : ℤ) ^ l s ≠ 0 := mul_ne_zero hB
    (pow_ne_zero _ (by exact_mod_cast hr.ne'))
  have poweq := mul_left_cancel₀ cne ht
  exact independent (k t - k s) (l t - l s) (by omega) (by omega) (by exact_mod_cast poweq)

private theorem primitiveBandFiniteness_fintype (subspace : RationalPadicSubspaceTheorem)
    (S : Alphabet) (hs : PrimeSet S) (I : Type) [Fintype I] :
    PrimitiveBandFiniteness S I := by
  classical
  let e := Fintype.equivFin I
  intro θ hp hlt
  apply Set.Finite.of_finite_image (f := fun z : I → ℤ => z ∘ e.symm)
    (s := {z | (∀ i, z i ≠ 0) ∧ MinimalZeroBlock z univ ∧
      (∀ k : ℕ, (∀ i, k ∣ (z i).natAbs) → k = 1) ∧
      ((∏ i, outsideBandMass S (z i).natAbs : ℕ) : ℝ) ≤ (minimalTupleHeight z : ℝ)^θ}) _ ?_
  · apply (primitiveBandFinitenessOfSubspace subspace S hs (Fintype.card I) θ hp hlt).subset
    rintro _ ⟨z, ⟨nz, block, prim, cost⟩, rfl⟩
    refine ⟨fun i => nz _, ⟨(block.1.map (f := e.toEmbedding)).mono (subset_univ _), ?_, ?_⟩,
      ?_, ?_⟩
    · exact (e.symm.sum_comp z).trans block.2.1
    · intro T ht hn
      let U := T.map e.symm.toEmbedding
      have Uprop : U ⊂ (univ : Finset I) := by
        apply Finset.ssubset_iff_subset_ne.mpr
        refine ⟨subset_univ _, ?_⟩
        intro eq
        have hcard := congrArg Finset.card eq
        have hlt := card_lt_card ht
        simp [U, Fintype.card_fin] at hcard hlt
        omega
      simpa only [U, sum_map, Function.comp_apply, Equiv.coe_toEmbedding] using
        block.2.2 U Uprop hn.map
    · intro k divides
      exact prim k (fun i => by simpa [e] using divides (e i))
    · have hheight : minimalTupleHeight (z ∘ e.symm) = minimalTupleHeight z := by
        unfold minimalTupleHeight
        apply le_antisymm
        · exact Finset.sup_le (fun i _ => le_sup (f := fun j => (z j).natAbs) (mem_univ (e.symm i)))
        · apply Finset.sup_le
          intro i _
          simpa only [Function.comp_apply, Equiv.symm_apply_apply] using
            (le_sup (s := univ) (f := fun j => ((z ∘ e.symm) j).natAbs) (mem_univ (e i)))
      rw [hheight]
      have eq := e.symm.prod_comp (fun j => outsideBandMass S (z j).natAbs)
      change ((∏ j, outsideBandMass S (z (e.symm j)).natAbs : ℕ) : ℝ) ≤ _
      rwa [eq]
  · intro x _ y _ eq
    funext i
    simpa only [Function.comp_apply, Equiv.symm_apply_apply] using congrFun eq (e i)

private theorem smoothPrimitiveBlock_finite (subspace : RationalPadicSubspaceTheorem)
    (S : Alphabet) (hs : PrimeSet S) (I : Type) [Fintype I] :
    {z : I → ℤ | (∀ i, z i ≠ 0) ∧ MinimalZeroBlock z univ ∧
      (∀ k : ℕ, (∀ i, k ∣ (z i).natAbs) → k = 1) ∧
      (∀ i, (z i).natAbs.primeFactors ⊆ S)}.Finite := by
  classical
  apply (primitiveBandFiniteness_fintype subspace S hs I (1/2) (by norm_num) (by norm_num)).subset
  intro z hz
  obtain ⟨nz, block, prim, smooth⟩ := hz
  refine ⟨nz, block, prim, ?_⟩
  have factor (i : I) : outsideBandMass S (z i).natAbs = 1 := by
    unfold outsideBandMass
    have eq : ((z i).natAbs.primeFactors.filter (fun p => p ∉ S)) = ∅ := by
      exact eq_empty_iff_forall_notMem.mpr (fun p hp => (mem_filter.mp hp).2 (smooth i (mem_filter.mp hp).1))
    rw [eq, prod_empty]
  simp only [factor, prod_const_one, Nat.cast_one]
  obtain ⟨i, _⟩ := block.1
  have pos : 1 ≤ minimalTupleHeight z :=
    (Int.natAbs_pos.mpr (nz i)).trans_le
      (le_sup (s := univ) (f := fun j => (z j).natAbs) (mem_univ i))
  exact Real.one_le_rpow (by exact_mod_cast pos) (by norm_num)

private theorem smoothNormalize {I : Type} [Fintype I] [Nonempty I] (S : Alphabet)
    (y : I → ℤ) (nz : ∀ i, y i ≠ 0) (block : MinimalZeroBlock y univ)
    (smooth : ∀ i, (y i).natAbs.primeFactors ⊆ S) :
    ∃ (g : ℕ) (z : I → ℤ), (∀ i, y i = (g : ℤ) * z i) ∧
      (∀ i, z i ≠ 0) ∧ MinimalZeroBlock z univ ∧
      (∀ k : ℕ, (∀ i, k ∣ (z i).natAbs) → k = 1) ∧
      (∀ i, (z i).natAbs.primeFactors ⊆ S) := by
  obtain ⟨g, z, _, read, zn, primitive, subsum⟩ := primitiveMinimalTuple y nz
  refine ⟨g, z, read, zn,
    ⟨block.1, (subsum _).mp block.2.1,
      fun T hT hn eq => block.2.2 T hT hn ((subsum _).mpr eq)⟩, primitive, ?_⟩
  intro i
  apply Finset.Subset.trans _ (smooth i)
  apply Nat.primeFactors_mono _ (Int.natAbs_ne_zero.mpr (nz i))
  exact ⟨g, by rw [read i, Int.natAbs_mul, Int.natAbs_natCast, mul_comm]⟩

private theorem eventualNoMinimalRayBlock (subspace : RationalPadicSubspaceTheorem)
    {I : Type} [Fintype I] (q : I → ℕ) (hq : ∀ i, 0 < q i)
    (independent : ∀ i j, i ≠ j → ∀ m n : ℕ, 0 < m → 0 < n → q i ^ m ≠ q j ^ n)
    (k : I → ℕ → ℕ) (hk : ∀ i, Tendsto (k i) atTop atTop) (a : I → ℤ) (ha : ∀ i, a i ≠ 0) :
    ∀ᶠ t : ℕ in atTop, ¬ MinimalZeroBlock (fun j => a j * (q j : ℤ)^k j t) univ := by
  classical
  let y (t : ℕ) (i : I) := a i * (q i : ℤ)^k i t
  have nz (t : ℕ) (i : I) : y t i ≠ 0 := mul_ne_zero (ha i)
    (pow_ne_zero _ (by exact_mod_cast (hq i).ne'))
  by_cases distinct : ∃ i j : I, i ≠ j
  · obtain ⟨i, j, ij⟩ := distinct
    have : Nonempty I := ⟨i⟩
    let S : Alphabet := univ.biUnion (fun j => (a j).natAbs.primeFactors ∪ (q j).primeFactors)
    have hS : PrimeSet S := by
      intro p hp
      obtain ⟨v, _, h⟩ := mem_biUnion.mp hp
      exact (mem_union.mp h).elim Nat.prime_of_mem_primeFactors Nat.prime_of_mem_primeFactors
    have supported (t : ℕ) (v : I) : (y t v).natAbs.primeFactors ⊆ S := by
      have ha' := Int.natAbs_ne_zero.mpr (ha v)
      have rule : ((q v)^k v t).primeFactors ⊆ (q v).primeFactors := by
        by_cases zero : k v t = 0
        · simp [zero]
        · rw [Nat.primeFactors_pow _ zero]
      change (a v * (q v : ℤ)^k v t).natAbs.primeFactors ⊆ S
      rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast,
        Nat.primeFactors_mul ha' (pow_ne_zero _ (hq v).ne')]
      intro p hp
      refine mem_biUnion.mpr ⟨v, mem_univ _, ?_⟩
      exact (mem_union.mp hp).elim (mem_union_left _) (fun hn => mem_union_right _ (rule hn))
    have norms := smoothPrimitiveBlock_finite subspace S hS I
    let Z := {z : I → ℤ | (∀ i, z i ≠ 0) ∧ MinimalZeroBlock z univ ∧
      (∀ k : ℕ, (∀ i, k ∣ (z i).natAbs) → k = 1) ∧
      (∀ i, (z i).natAbs.primeFactors ⊆ S)}
    change Z.Finite at norms
    have all (z : Z) :
        {t | (a i * z.val j) * (q i : ℤ)^k i t =
          (a j * z.val i) * (q j : ℤ)^k j t}.Finite :=
      fixedRayRatio_finite (hq j) (independent i j ij) (k i) (k j) (hk i) (hk j)
        (mul_ne_zero (ha j) (z.property.1 i))
    let _ := norms.fintype
    have finite := Set.finite_iUnion all
    rw [← Nat.cofinite_eq_atTop]
    apply eventually_cofinite.mpr
    simp only [not_not]
    apply finite.subset
    intro t ht
    obtain ⟨g, z, write, zn, minimal, prim, sm⟩ := smoothNormalize S (y t) (nz t) ht (supported t)
    refine Set.mem_iUnion.mpr ⟨⟨z, zn, minimal, prim, sm⟩, ?_⟩
    change (a i * z j) * _ = (a j * z i) * _
    calc
      _ = y t i * z j := by dsimp [y]; ring
      _ = y t j * z i := by rw [write i, write j]; ring
      _ = _ := by dsimp [y]; ring
  · push Not at distinct
    apply Eventually.of_forall
    intro t h
    obtain ⟨i, _⟩ := h.1
    let _ : Subsingleton I := ⟨distinct⟩
    have one : (univ : Finset I) = {i} := by ext j; simp [Subsingleton.elim j i]
    exact nz t i (by simpa only [one, sum_singleton] using h.2.1)

/-- A nonzero integer combination of positive powers of pairwise
multiplicatively independent bases is eventually nonzero when every
depth tends to infinity. One base may be one for a constant term. -/
theorem rayPowerSum_eventually_ne_zero (subspace : RationalPadicSubspaceTheorem)
    {I : Type} [Fintype I] (q : I → ℕ) (hq : ∀ i, 0 < q i)
    (independent : ∀ i j, i ≠ j → ∀ m n : ℕ, 0 < m → 0 < n → q i ^ m ≠ q j ^ n)
    (k : I → ℕ → ℕ) (hk : ∀ i, Tendsto (k i) atTop atTop) (a : I → ℤ) (ha : a ≠ 0) :
    ∀ᶠ t : ℕ in atTop, (∑ i, a i * (q i : ℤ)^k i t) ≠ 0 := by
  classical
  let support := (univ : Finset I).filter fun i => a i ≠ 0
  have hn : support.Nonempty := by
    by_contra! h
    apply ha
    funext i
    by_contra hi
    exact notMem_empty i (h ▸ (mem_filter.mpr ⟨mem_univ _, hi⟩ : i ∈ support))
  let y (t : ℕ) (i : I) := a i * (q i : ℤ)^k i t
  have excludes (T : Finset I) (hT : T ⊆ support) :
      ∀ᶠ t : ℕ in atTop, ¬ MinimalZeroBlock (y t) T := by
    have dep := eventualNoMinimalRayBlock subspace
      (fun i : T => q i) (fun i => hq i)
      (fun i j ne => independent i j (fun h => ne (Subtype.ext h)))
      (fun i : T => k i) (fun i => hk i) (fun i : T => a i)
      (fun i => (mem_filter.mp (hT i.property)).2)
    filter_upwards [dep] with t bad h
    apply bad
    refine ⟨⟨⟨h.1.choose, h.1.choose_spec⟩, mem_univ _⟩, ?_, ?_⟩
    · have eq := sum_attach T (y t)
      change (∑ j : T, y t j) = 0
      rw [Finset.univ_eq_attach, eq]
      exact h.2.1
    · intro U prop hU hz
      let e : T ↪ I := Function.Embedding.subtype _
      have whole : (univ : Finset T).map e = T := by
        ext j
        constructor
        · rintro hj
          obtain ⟨v, _, rfl⟩ := mem_map.mp hj
          exact v.property
        · intro hj
          exact mem_map.mpr ⟨⟨j, hj⟩, mem_univ _, rfl⟩
      have strict : U.map e ⊂ T :=
        (congrArg (fun V : Finset I => U.map e ⊂ V) whole).mp (map_ssubset_map.mpr prop)
      have sumZero : (∑ j ∈ U.map e, y t j) = 0 := (sum_map ..).trans hz
      exact h.2.2 _ strict hU.map sumZero
  have both : ∀ᶠ t : ℕ in atTop, ∀ T ∈ support.powerset, ¬ MinimalZeroBlock (y t) T :=
    (eventually_all_finset support.powerset).mpr fun T hT => excludes T (mem_powerset.mp hT)
  filter_upwards [both] with t no zero
  have zeroSupport : ∑ i ∈ support, y t i = 0 := by
    rw [← sum_subset (show support ⊆ univ from subset_univ _) (fun i _ hi => ?_)] at zero
    · exact zero
    · have ai : a i = 0 := by simpa [support] using hi
      simp [ai]
  obtain ⟨blocks, minimal, cover, _⟩ := partitionZeroSum (y t) support zeroSupport
  obtain ⟨i, hi⟩ := hn
  rw [← cover] at hi
  obtain ⟨T, hT, _⟩ := mem_biUnion.mp hi
  have sub : T ⊆ support := by
    intro j hj
    rw [← cover]
    exact mem_biUnion.mpr ⟨T, hT, hj⟩
  exact no T (mem_powerset.mpr sub) (minimal _ hT)

/-- The gap tends to infinity in absolute value. The extra coordinate
with base one allows any fixed integer on the right of the equality. -/
theorem rayPowerSum_eventually_abs_gt (subspace : RationalPadicSubspaceTheorem)
    {I : Type} [Fintype I] (q : I → ℕ) (hq : ∀ i, 2 ≤ q i)
    (independent : ∀ i j, i ≠ j → ∀ m n : ℕ, 0 < m → 0 < n → q i ^ m ≠ q j ^ n)
    (k : I → ℕ → ℕ) (hk : ∀ i, Tendsto (k i) atTop atTop) (a : I → ℤ) (ha : a ≠ 0)
    (B : ℤ) :
    ∀ᶠ t : ℕ in atTop, B < |∑ i, a i * (q i : ℤ)^k i t| := by
  classical
  let q' : Option I → ℕ := fun i => i.elim 1 q
  let k' : Option I → ℕ → ℕ := fun i => i.elim id k
  have qpos (i : Option I) : 0 < q' i := by
    cases i with
    | none => exact zero_lt_one
    | some i => have := hq i; exact Nat.zero_lt_of_lt (by omega : 1 < q i)
  have ktend (i : Option I) : Tendsto (k' i) atTop atTop := by
    cases i with
    | none => exact tendsto_id
    | some i => exact hk i
  have separated (i j : Option I) (ne : i ≠ j) (m n : ℕ) (hm : 0 < m) (hn : 0 < n) :
      q' i ^ m ≠ q' j ^ n := by
    cases i <;> cases j
    · exact (ne rfl).elim
    · rename_i j
      have hh := hq j
      simpa [q'] using (one_lt_pow₀ (by omega : 1 < q j) hn.ne').ne
    · rename_i i
      have hh := hq i
      simpa [q'] using (one_lt_pow₀ (by omega : 1 < q i) hm.ne').ne'
    · exact independent _ _ (fun h => ne (congrArg some h)) m n hm hn
  have point (c : ℤ) : ∀ᶠ t : ℕ in atTop, (∑ i, a i * (q i : ℤ)^k i t) ≠ c := by
    let a' : Option I → ℤ := fun i => i.elim (-c) a
    have nonzero : a' ≠ 0 := by
      intro eq
      apply ha
      funext i
      exact congrFun eq (some i)
    filter_upwards [rayPowerSum_eventually_ne_zero subspace q' qpos separated k' ktend a' nonzero]
      with t neq eq
    apply neq
    simp [Fintype.sum_option, q', k', a', eq]
  have finite : ∀ᶠ t : ℕ in atTop, ∀ c ∈ Finset.Icc (-B) B,
      (∑ i, a i * (q i : ℤ)^k i t) ≠ c :=
    (eventually_all_finset (Finset.Icc (-B) B)).mpr fun c _ => point c
  filter_upwards [finite] with t disjoint
  by_contra! h
  exact disjoint _ (mem_Icc.mpr (abs_le.mp h)) rfl

end ArticleI.Manuscript
