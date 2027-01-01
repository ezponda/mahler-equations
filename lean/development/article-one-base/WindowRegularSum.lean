import WindowRegularTrace

/-! The row entry is a signed sum over one fixed finite set of
near-shift vectors. Its definition can be used at every multiplier
node without changing the shift labels. -/
noncomputable section
namespace ArticleI.Manuscript.WindowRawArrays
open scoped Classical
open Finset ArticleI.LabelledCoefficients
set_option maxHeartbeats 5000000

variable {S : Alphabet} {I : Type} [Fintype I] {G : ℕ} {a : I → S →₀ ℕ}
variable {L δ mesh C₁ : ℝ} {K₀ : ℕ}
variable {X Y : Type} {g : X ⊕ Y → Series} {e : ∀ j, WindowFactorExpansion (g j)}
variable {m : (X ⊕ Y) →₀ ℕ} {N : ℕ} {P : WindowBoxTag S G I → Polynomial ℤ}

/-- The regular row of the signed identity is the advertised finite
set of shifted Taylor values. The finite family of tags is indexed
by good near choices, and can be fixed independently of the unit
multipliers whenever the cutoff includes the target. -/
theorem regularRowChoiceSum
    (hs : PrimeSet S) (cover : TaggedCoverAt S G a L δ mesh C₁ K₀)
    (u : I → ℕ) (regular : Finset I) (j : I) (i : MixedCopy m) (NP B : ℕ)
    (l : IntegralSeedLabel) (notImpulse : l ≠ .impulse)
    (label : ∀ t : CopyTag (e := e) (N := N) (mixedLabel m i), copySeed (mixedLabel m i) t = l)
    (tag : GoodNearChoices a j P l.conductor B → CopyTag (e := e) (N := N) (mixedLabel m i))
    (inj : Function.Injective (copyDilation (e := e) (N := N) (mixedLabel m i)))
    (dilation : ∀ d, copyDilation (mixedLabel m i) (tag d) = index S (a j)/d.val.multiplier)
    (fits : ∀ d : GoodNearChoices a j P l.conductor B, d.val.total (a j) L δ < u j*index S (a j))
    (boxCap : ∀ q ∈ windowBoxPositions S G a δ mesh, (P q).natDegree ≤ B)
    (nCap : (windowBoxPositions S G a δ mesh).card ≤ NP)
    (hj : j ∈ regular) (up : 0 < u j)
    (sm : ∀ t : CopyTag (e := e) (N := N) (mixedLabel m i), (copyDilation (mixedLabel m i) t).primeFactors ⊆ S)
    (cs : l.conductor.primeFactors ⊆ S)
    (budget : ∀ p : S, l.conductor.factorization p.val+NP ≤ K₀)
    (coprime : ∀ p : S, ¬ p.val ∣ u j)
    (crt : ∀ (p : S) q, q ∈ windowBoxPositions S G a δ mesh →
      ∀ d ∈ (P q).support, d ≠ 0 →
      let H := windowBoxSize S a L δ mesh q
      d*(H/p.val^H.factorization p.val) ≡ 1 [MOD p.val^(NP+1)])
    (sieve : ∀ (t : CopyTag (e := e) (N := N) (mixedLabel m i))
      (A : Finset (WindowBoxTag S G I)) (d : WindowBoxTag S G I → ℕ), (∀ q, d q ≤ B) →
      let s₀ := copyDilation (mixedLabel m i) t
      ⌊L^δ⌋₊ < l.conductor * (s₀/s₀.gcd (index S (a j))) →
      ¬ u j*index S (a j) ≡ (∑ q ∈ A, d q * windowBoxSize S a L δ mesh q) [MOD s₀])
    (constant : ∀ q ∈ windowBoxPositions S G a δ mesh, (P q).coeff 0 ≠ 0) :
    let s := taggedSlotSpec (G := G) a δ mesh u regular
    rowEntry (e := e) (N := N) (H := windowBoxSize S a L δ mesh) (P := P) s j i =
      ∑ d : GoodNearChoices a j P l.conductor B,
        copyScalar (mixedLabel m i) (tag d) *
          PowerSeries.coeff (d.val.multiplier*u j-d.val.correction (a j) L δ) l.series *
          d.val.weights P j := by
  intro s
  let positions := windowBoxPositions S G a δ mesh
  let V := SlotWord (e := e) (N := N) (H := windowBoxSize S a L δ mesh) (P := P) s j i
  let rwgt (v : V) := SlotWord.weight (e := e) (m := m) (N := N) (P := P)
    (H := windowBoxSize S a L δ mesh) s (j := j) (i := i) v
  let C := GoodNearChoices a j P l.conductor B
  let t (d : C) := d.val.multiplier*u j-d.val.correction (a j) L δ
  let α (d : C) := copyScalar (mixedLabel m i) (tag d)
  let β (d : C) := PowerSeries.coeff (t d) l.series
  let active (d : C) := α d ≠ 0 ∧ β d ≠ 0
  let Live := {d : C // active d}
  have restored (d : Live) : ∃ v : V,
      v.val.1 = tag d.val ∧ v.val.2.1.val = t d.val ∧
        (∀ q : positions, (v.val.2.2 q).val = nearDegree j (fun p => (d.val.val p).val) q.val) ∧
        rwgt v = α d.val*β d.val*d.val.val.weights P j := by
    have seedEq := label (tag d.val)
    have good : d.val.val.good P a j (copySeed (mixedLabel m i) (tag d.val)).conductor := by
      rw [seedEq]
      exact d.val.property
    obtain ⟨v,hv,ht,he,hw⟩ := restoreRegularWord hs cover u regular j hj i B d.val.val (tag d.val)
      (fun eq => notImpulse (seedEq.symm.trans eq)) good (fits d.val) (dilation d.val) d.property.1 (by
        rw [seedEq]; exact d.property.2) constant
    rw [seedEq] at hw
    exact ⟨v,hv,ht,he,hw⟩
  let restore (d : Live) := (restored d).choose
  have restoration (d : Live) := (restored d).choose_spec
  have reindex : Function.Bijective restore := by
    constructor
    · intro d d' same
      apply Subtype.ext
      apply Subtype.ext
      funext p
      apply Fin.ext
      by_cases position : windowNearEmbedding S G j p ∈ positions
      · let q : positions := ⟨windowNearEmbedding S G j p,position⟩
        have left := (restoration d).2.2.1 q
        have right := (restoration d').2.2.1 q
        have sl : nearDegree j (fun p => (d.val.val p).val) q.val = (d.val.val p).val :=
          nearDegree_on (G := G) j (fun p => (d.val.val p).val) p
        have sr : nearDegree j (fun p => (d'.val.val p).val) q.val = (d'.val.val p).val :=
          nearDegree_on (G := G) j (fun p => (d'.val.val p).val) p
        exact (left.trans sl).symm.trans
          ((congrArg (fun v : V => (v.val.2.2 q).val) same).trans (right.trans sr))
      · have zero (d : C) : (d.val p).val = 0 := by
          by_contra nz
          have vp := (d.property p (mem_filter.mpr ⟨mem_univ _,nz⟩)).1
          apply position
          change Sum.inr (j,p) ∈ windowBoxPositions S G a δ mesh
          rw [windowBoxPositions]
          exact inr_mem_disjSum.mpr (mem_filter.mpr ⟨mem_univ _,vp⟩)
        rw [zero d.val,zero d'.val]
    · intro v
      have seedEq := label v.val.1
      obtain ⟨d,hd,dil,ht,he,_⟩ := traceRegularWord hs cover u regular j i v NP B boxCap nCap hj up
        (sm _) (by rwa [seedEq]) (by rwa [seedEq]) coprime crt
        (fun A d bounded bad _ => sieve v.val.1 A d bounded (by rwa [← seedEq])) constant
      let c : C := ⟨d,by simpa only [seedEq] using hd⟩
      have tagEq : tag c = v.val.1 := inj ((dilation c).trans dil.symm)
      have good : active c := by
        have nz := v.property.seed
        rw [ht,seedEq] at nz
        exact ⟨by simpa only [α,tagEq] using v.property.scalar,nz⟩
      let d' : Live := ⟨c,good⟩
      have value := restoration d'
      refine ⟨d',Subtype.ext (Prod.ext (value.1.trans tagEq) (Prod.ext (Fin.ext (value.2.1.trans ht.symm)) ?_))⟩
      funext q
      exact Fin.ext ((value.2.2.1 q).trans (he q).symm)
  let equiv : Live ≃ V := Equiv.ofBijective restore reindex
  let weight (d : C) := α d*β d*d.val.weights P j
  have rowRead : rowEntry (e := e) (N := N) (P := P)
      (H := windowBoxSize S a L δ mesh) s j i = ∑ v : V, rwgt v := by
    unfold rowEntry
    apply sum_congr (by ext; simp)
    intro _ _
    rfl
  calc
    _ = ∑ v : V, rwgt v := rowRead
    _ = ∑ d : Live, weight d.val := (Fintype.sum_equiv equiv (fun d => weight d.val)
      rwgt (fun d => (restoration d).2.2.2.symm)).symm
    _ = ∑ d ∈ (univ : Finset C).filter active, weight d :=
      (sum_subtype _ (fun d => mem_filter_univ d) weight).symm
    _ = _ := by
      rw [sum_filter]
      apply sum_congr rfl
      intro d _
      by_cases h : active d
      · rw [if_pos h]
      · rw [if_neg h]
        change 0 = α d*β d*d.val.weights P j
        by_cases zero : α d = 0
        · rw [zero,zero_mul,zero_mul]
        · have zero' : β d = 0 := by
            by_contra nz
            exact h ⟨zero,nz⟩
          rw [zero',mul_zero,zero_mul]

end ArticleI.Manuscript.WindowRawArrays
