import ArticleOne.I4ContactoAngleSign
open ArticleI MeasureTheory Set Finset
open scoped ENNReal Classical
namespace I4Contacto.Angles
noncomputable section

def neighbours (G : ℕ) : Finset ℤ := (Finset.Icc (-(G:ℤ)) G).erase 0

lemma mem_neighbours {G : ℕ} {h : ℤ} :
    h ∈ neighbours G ↔ h ≠ 0 ∧ |h| ≤ (G:ℤ) := by
  simp [neighbours,abs_le]

lemma card_neighbours (G : ℕ) : (neighbours G).card = 2*G := by
  unfold neighbours
  rw [card_erase_of_mem (Finset.mem_Icc.mpr ⟨by omega,by omega⟩),Int.card_Icc]
  omega

theorem scoreFromSampling {Ω ι I : Type} [MeasurableSpace Ω] [Fintype ι]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {S : Alphabet} {f : I → Series}
    (hs : PrimeSet S) (sol : ∀ i, SolutionOn S (f i)) (data : ∀ i, Effective.Data S (f i))
    {M M₀ H J d : ℕ} (hm : M₀ ≤ M) (pm : 0 < M) (gh : M^2 < H) (hi : H ≤ 4^M)
    (θ : Ω → ι → ℝ) (sgn : Ω → ι → ℤ → ℤ) (unit : ∀ ω i x, |sgn ω i x| ≤ 1)
    {δ : ℝ} (pd : 0 ≤ δ)
    (test : ∀ ω, ∀ a ∈ multipleSet S H M J (Effective.support data),
      ∃ E : Finset ι, E.card ≤ 1 ∧ ∀ i ∉ E, near (θ ω i) a δ)
    (z : ℤ) (bad : ℤ → Set Ω)
    (stable : ∀ j ω, ω ∉ bad j → ∀ h : ℤ, |h| ≤ (M^2:ℕ) →
      ∀ i n, near (θ ω i) n (d*δ) → sgn ω i (j+h+n) = sgn ω i (j+h))
    (mtop : ∀ j : ℤ, MeasurableSet {ω | z+2*d ≤ ∑ i, sgn ω i j})
    (mlose : ∀ j : ℤ, MeasurableSet {ω | z-2*d ≤ ∑ i, sgn ω i j})
    (mbad : ∀ j, MeasurableSet (bad j))
    {a b c : ENNReal}
    (lower : ∀ j ∈ Finset.Icc (0:ℤ) H, a ≤ μ {ω | z+2*d ≤ ∑ i, sgn ω i j})
    (margin : ∀ j ∈ Finset.Icc (0:ℤ) H, μ (bad j) ≤ b)
    (pair : ∀ j ∈ Finset.Icc (0:ℤ) H, ∀ h ∈ neighbours (M^2),
      μ ({ω | z+2*d ≤ ∑ i, sgn ω i j} ∩ {ω | z-2*d ≤ ∑ i, sgn ω i (j+h)}) ≤ c)
    (budget : b + ((2*M^2:ℕ):ENNReal)*c + ENNReal.ofReal (1/(16*(M:ℝ)^2)) < a) :
    Effective.Available51 hs data d J M₀ (1/16) H := by
  let G := M^2
  let centres := Finset.Icc (0:ℤ) H
  let hit (j : ℤ) : Set Ω := {ω | z+2*d ≤ ∑ i, sgn ω i j}
  let lose (j : ℤ) : Set Ω := {ω | z-2*d ≤ ∑ i, sgn ω i j}
  let rejected (j : ℤ) := bad j ∪ ⋃ h ∈ neighbours G, lose (j+h)
  let good (j : ℤ) := hit j \ rejected j
  let p : ℝ := 1/(16*(M:ℝ)^2)
  have ppos : 0 < p := by unfold p;positivity
  have meas (j : ℤ) : MeasurableSet (good j) :=
    (mtop j).diff ((mbad j).union (MeasurableSet.biUnion
      (neighbours G).countable_toSet (fun h _ => mlose (j+h))))
  have retained (j : ℤ) (hj : j ∈ centres) : ENNReal.ofReal p ≤ μ (good j) := by
    refine (pointwiseRetention μ (neighbours G) (hit j) (bad j) (fun h => lose (j+h))
      (mtop j) (mbad j) (fun h _ => mlose (j+h)) (lower j hj) (margin j hj) (pair j hj) ?_).le
    simpa only [card_neighbours] using budget
  have num : centres.card = H+1 := by unfold centres;rw [Int.card_Icc];omega
  have bound : (⌊(H:ℝ)*p⌋₊:ENNReal) < (centres.card:ENNReal)*ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_natCast centres.card,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    have positive : 0 < (centres.card:ℝ)*p := by
      rw [num]
      exact mul_pos (by positivity) ppos
    refine (ENNReal.ofReal_lt_ofReal_iff positive).mpr ?_
    have h := Nat.floor_le (show 0 ≤ (H:ℝ)*p by positivity)
    rw [num,Nat.cast_succ]
    linarith
  obtain ⟨ω,hω⟩ := existsManyCentres μ centres good (fun j _ => meas j) retained bound
  let C := (centres.filter fun j => ω ∈ good j).toList
  have member (j : ℤ) (hj : j ∈ C) : j ∈ centres ∧ ω ∈ good j :=
    mem_filter.mp (mem_toList.mp hj)
  have size : (1/16:ℝ)*H ≤ ((M^2:ℕ):ℝ)*C.length := by
    have le : (H:ℝ)*p ≤ C.length := by
      have transfer (dec : DecidablePred (fun i => ω ∈ good i))
          (h : ⌊(H:ℝ)*p⌋₊ < (@Finset.filter _ _ dec centres).card) :
          ⌊(H:ℝ)*p⌋₊ < C.length := by
        have eq : @Finset.filter _ _ dec centres = C.toFinset := by
          ext x
          simp only [C,List.mem_toFinset,mem_toList,mem_filter]
        rw [eq,List.toFinset_card_of_nodup (nodup_toList _)] at h
        exact h
      exact (Nat.lt_floor_add_one _).le.trans
        (by exact_mod_cast Nat.succ_le_of_lt (transfer _ hω))
    have h := (div_le_iff₀ (show 0 < 16*(M:ℝ)^2 by positivity)).mp
      (show (H:ℝ)/(16*(M:ℝ)^2) ≤ C.length by
        simpa only [p,div_eq_mul_inv,one_mul] using le)
    push_cast
    linarith only [h]
  refine scoreAvailable hs sol data hm pm gh hi (θ ω) (sgn ω) (unit ω) pd
    (test ω) C (fun j hj => Finset.mem_Icc.mp (member j hj).1) (nodup_toList _) size z
    (fun j hj => stable j ω (fun h => (member j hj).2.2 (Or.inl h)))
    (fun j hj => (member j hj).2.1) ?_
  intro j hj h hn ha
  exact lt_of_not_ge (fun z => (member j hj).2.2
    (Or.inr (mem_iUnion₂.mpr ⟨h,mem_neighbours.mpr ⟨hn,by exact_mod_cast ha⟩,z⟩)))
