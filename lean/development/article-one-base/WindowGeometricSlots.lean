import WindowGeometricWords
import WindowSignedMonomial

/-! A local option satisfying the sieve has a bounded target quotient.
This verifies slot separation for the restored words as well as for
the words read from an isolated summand. -/
noncomputable section
namespace ArticleI.Manuscript.WindowRawArrays
open scoped Classical
open Finset Filter ArticleI.LabelledCoefficients

variable {S : Alphabet} {I : Type} [Fintype I] {G : ℕ} {a : I → S →₀ ℕ}
variable {L δ mesh C₁ : ℝ} {K₀ : ℕ}
variable {X Y : Type} {g : X ⊕ Y → Series} {e : ∀ j, WindowFactorExpansion (g j)}
variable {m : (X ⊕ Y) →₀ ℕ} {N : ℕ} {P : WindowBoxTag S G I → Polynomial ℤ}

private theorem natIndexPositive {label : IntegralSeedLabel} {j : ℕ}
    (h : PowerSeries.coeff j label.series ≠ 0) : 0 < j := by
  apply Nat.pos_of_ne_zero
  intro z
  apply h
  rw [z,PowerSeries.coeff_zero_eq_constantCoeff_apply,label.allowed.1]

/-- Every admissible local word has a bounded quotient between its
target's smooth factor and the dilation in its operator tag. -/
theorem geometricSlotQuotient
    (hs : PrimeSet S) (cover : TaggedCoverAt S G a L δ mesh C₁ K₀)
    (u : I → ℕ) (regular : Finset I) (j : I) (i : MixedCopy m)
    (v : SlotWord (e := e) (N := N) (P := P) (H := windowBoxSize S a L δ mesh)
      (taggedSlotSpec (G := G) a δ mesh u regular) j i)
    (NP B : ℕ) (boxCap : ∀ k ∈ windowBoxPositions S G a δ mesh, (P k).natDegree ≤ B)
    (nCap : (windowBoxPositions S G a δ mesh).card ≤ NP)
    (one : j ∉ regular → u j = 1) (up : 0 < u j)
    (sm : (copyDilation (mixedLabel m i) v.val.1).primeFactors ⊆ S)
    (cs : (copySeed (mixedLabel m i) v.val.1).conductor.primeFactors ⊆ S)
    (budget : ∀ p : S, (copySeed (mixedLabel m i) v.val.1).conductor.factorization p.val+NP ≤ K₀)
    (coprime : ∀ p : S, ¬ p.val ∣ u j)
    (crt : ∀ (p : S) k, k ∈ windowBoxPositions S G a δ mesh →
      ∀ d ∈ (P k).support, d ≠ 0 →
      let H := windowBoxSize S a L δ mesh k
      d*(H/p.val^H.factorization p.val) ≡ 1 [MOD p.val^(NP+1)])
    (sieve : ∀ (A : Finset (WindowBoxTag S G I)) (d : WindowBoxTag S G I → ℕ), (∀ k, d k ≤ B) →
      let s₀ := copyDilation (mixedLabel m i) v.val.1
      ⌊L^δ⌋₊ < (copySeed (mixedLabel m i) v.val.1).conductor * (s₀/s₀.gcd (index S (a j))) →
      j ∈ regular →
      ¬ u j*index S (a j) ≡ (∑ k ∈ A, d k * windowBoxSize S a L δ mesh k) [MOD s₀]) :
    ∃ b : ℕ, 0 < b ∧ b ≤ (∏ p : S, p.val) ∧
      index S (a j) = b * copyDilation (mixedLabel m i) v.val.1 := by
  let label := copySeed (mixedLabel m i) v.val.1
  let s₀ := copyDilation (mixedLabel m i) v.val.1
  let t₀ := v.val.2.1.val
  let d₀ := extendFilter a δ mesh (fun k => (v.val.2.2 k).val)
  let A := (windowBoxPositions S G a δ mesh).filter (fun k => d₀ k ≠ 0)
  have read : (∑ k ∈ A, d₀ k * windowBoxSize S a L δ mesh k) =
      ∑ k : windowBoxPositions S G a δ mesh, (v.val.2.2 k).val * windowBoxSize S a L δ mesh k.val := by
    rw [← sum_extendFilter a δ mesh L]
    apply sum_subset (subset_univ A)
    intro k _ h
    by_cases hk : k ∈ windowBoxPositions S G a δ mesh
    · have z : d₀ k = 0 := by
        by_contra nz
        exact h (mem_filter.mpr ⟨hk,nz⟩)
      simp [z]
    · simp [d₀,extendFilter,hk]
  have bal : u j*index S (a j) = (∑ k ∈ A, d₀ k * windowBoxSize S a L δ mesh k)+t₀*s₀ := by
    rw [read,add_comm]
    exact v.property.degree.symm
  have sp : 0 < s₀ := copyDilation_pos _ _
  have tp : 0 < t₀ := natIndexPositive v.property.seed
  have hA : A ⊆ windowBoxPositions S G a δ mesh := filter_subset _ _
  have dCap (k : WindowBoxTag S G I) : d₀ k ≤ B := by
    by_cases hk : k ∈ windowBoxPositions S G a δ mesh
    · have eq : d₀ k = (v.val.2.2 ⟨k,hk⟩).val := extendFilter_on a δ mesh (fun q => (v.val.2.2 q).val) ⟨k,hk⟩
      rw [eq]
      exact (Nat.le_of_lt_succ (v.val.2.2 ⟨k,hk⟩).isLt).trans (boxCap k hk)
    · simp [d₀,extendFilter,hk]
  by_cases hj : j ∈ regular
  · have exterior := v.property.exterior hj
    have supp (k) (hk : k ∈ A) : d₀ k ∈ (P k).support ∧ d₀ k ≠ 0 := by
      have present := hA hk
      refine ⟨?_,(mem_filter.mp hk).2⟩
      rw [show d₀ k = (v.val.2.2 ⟨k,present⟩).val from extendFilter_on a δ mesh (fun q => (v.val.2.2 q).val) ⟨k,present⟩]
      exact Polynomial.mem_support_iff.mpr (v.property.filter ⟨k,present⟩)
    obtain ⟨T,eq,present,fits⟩ := cover.regularSlot hs j NP (u j) s₀ t₀ up sp tp
      label v.property.seed sm cs exterior budget coprime A ((card_le_card hA).trans nCap)
      hA d₀ P supp (fun p k hk => crt p k (hA hk)) (fun bad => sieve A d₀ dCap bad hj) bal
    let d₁ (p : S) := d₀ (windowNearEmbedding S G j p)
    have room : ∑ p ∈ T, d₁ p * nearWindowBox S (a j) p (windowPadding S L δ) < u j*index S (a j) := by
      rw [bal,show (∑ p ∈ T, d₁ p * nearWindowBox S (a j) p (windowPadding S L δ)) =
          ∑ k ∈ A, d₀ k * windowBoxSize S a L δ mesh k by rw [← eq,sum_map]; rfl]
      exact Nat.lt_add_of_pos_right (Nat.mul_pos tp sp)
    have inv := inverseWindowSlot S hs (a j) (windowPadding S L δ) d₁ T label.conductor
      (u j) label.conductor_pos present room
    let b := ∏ p ∈ T, p.val
    have bp : 0 < b := prod_pos fun p _ => (hs p p.property).pos
    have bCap : b ≤ ∏ p : S, p.val := by
      apply prod_le_prod_of_subset_of_one_le₀ (subset_univ _) (fun _ _ => Nat.zero_le _)
      intro p _ _
      exact (hs p p.property).pos
    refine ⟨b,bp,bCap,?_⟩
    change index S (a j) = b*s₀
    rw [mul_comm,show s₀ = index S (a j)/b from fits.1]
    exact inv.2.2.2.1.symm
  · have impulse : label = .impulse := by
      by_contra nimp
      exact hj (v.property.typeOf.mpr nimp)
    have t1 : t₀ = 1 := by
      have nz : PowerSeries.coeff t₀ label.series ≠ 0 := v.property.seed
      rw [impulse,IntegralSeedLabel.impulseCoefficients] at nz
      by_contra bad
      exact nz (if_neg bad)
    have zero : A = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro k hk
      have present := hA hk
      have nz : ((v.val.2.2 ⟨k,present⟩).val) ≠ 0 := by
        have h := (mem_filter.mp hk).2
        rw [show d₀ k = (v.val.2.2 ⟨k,present⟩).val from extendFilter_on a δ mesh (fun q => (v.val.2.2 q).val) ⟨k,present⟩] at h
        exact h
      have own : (taggedSlotSpec (G := G) a δ mesh u regular).near j ⟨k,present⟩ :=
        by_contra fun no => nz (v.property.off _ no)
      obtain ⟨p,hp⟩ := own
      change k = Sum.inr (j,p) at hp
      have exp : 0 < a j p := by
        rw [hp,windowBoxPositions] at present
        exact (mem_filter.mp (inr_mem_disjSum.mp present)).2
      have large : index S (a j) < windowBoxSize S a L δ mesh k := by
        rw [hp]
        exact_mod_cast (cover.nearSize j p exp).1 j
      have bounded := (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero (mem_filter.mp hk).2)).trans
        (single_le_sum (s := A) (f := fun k => d₀ k * windowBoxSize S a L δ mesh k)
          (fun _ _ => Nat.zero_le _) hk)
      rw [one hj,one_mul] at bal
      have upper := bounded.trans ((Nat.le_add_right _ _).trans_eq bal.symm)
      exact large.not_ge upper
    rw [zero,sum_empty,t1,one_mul,one hj,one_mul,zero_add] at bal
    have bpos : 0 < ∏ p : S, p.val := prod_pos fun (p : S) _ => (hs p p.property).pos
    exact ⟨1,Nat.one_pos,Nat.succ_le_of_lt bpos,by simpa only [one_mul] using bal⟩

/-- Every periodic ray occurrence in the residual degree fits a
small position. Neither the impulse nor the empty ray list needs
a covering position. -/
theorem geometricRayCover (cover : TaggedCoverAt S G a L δ mesh C₁ K₀)
    (fmax h : ℕ) (room : (fmax:ℝ)*h ≤ L^(1-δ))
    (r : RayWord (e := e) (m := m) (N := N) h)
    (sm : ∀ j, (copyDilation (rayLabel m j) (r.val j).1).primeFactors ⊆ S)
    (cs : ∀ j, (copySeed (rayLabel m j) (r.val j).1).conductor.primeFactors ⊆ S)
    (cap : ∀ j, (copySeed (rayLabel m j) (r.val j).1).conductor ≤ fmax) :
    ∀ j : RayCopy m, copySeed (rayLabel m j) (r.val j).1 ≠ .impulse →
      ∃ k ∈ windowBoxPositions S G a δ mesh ∩ windowSmallPositions S G a δ mesh,
        (copySeed (rayLabel m j) (r.val j).1).conductor *
          copyDilation (rayLabel m j) (r.val j).1 ∣ windowBoxSize S a L δ mesh k := by
  intro j _
  let f := (copySeed (rayLabel m j) (r.val j).1).conductor
  let s := copyDilation (rayLabel m j) (r.val j).1
  have fp : 0 < f := (copySeed (rayLabel m j) (r.val j).1).conductor_pos
  have sp : 0 < s := copyDilation_pos _ _
  have tp := natIndexPositive (r.property.seed j)
  have ss : s ≤ h := by
    have le : s ≤ (r.val j).2.val*s := Nat.le_mul_of_pos_left _ tp
    exact (le.trans (single_le_sum (s := (univ : Finset (RayCopy m))) (f := fun i =>
      (r.val i).2.val*copyDilation (rayLabel m i) (r.val i).1) (fun _ _ => Nat.zero_le _) (mem_univ j))).trans_eq
      r.property.degree
  have smooth : (f*s).primeFactors ⊆ S := by
    rw [Nat.primeFactors_mul fp.ne' sp.ne']
    exact union_subset (cs j) (sm j)
  have limit : ((f*s:ℕ):ℝ) ≤ L^(1-δ) :=
    (by exact_mod_cast Nat.mul_le_mul (cap j) ss : ((f*s:ℕ):ℝ) ≤ (fmax:ℝ)*h).trans room
  obtain ⟨k,hk,div,_⟩ := cover.smallCover (f*s) (Nat.mul_pos fp sp) smooth limit
  exact ⟨.inl k,mem_inter.mpr ⟨hk,mem_filter.mpr ⟨hk,trivial⟩⟩,div⟩

/-- The arithmetic sieve supplied by the actual multiplier grid
separates all local options, including the ones constructed in the
inverse direction of the signed count. -/
theorem geometricGridSeparates
    (hs : PrimeSet S) (cover : TaggedCoverAt S G a L δ mesh C₁ K₀)
    (regular : Finset I) (f fstar B k NP : ℕ) {ρ : ℝ}
    (grid : WindowSlotGrid S (fun j => index S (a j)) (windowBoxSize (J := G) S a L δ mesh)
      regular f fstar B k L ρ δ)
    (residue : I → WindowResidue f) (cell : I → Fin k)
    (positive : ∀ j, 0 < grid.u j (residue j) (cell j))
    (boxCap : ∀ q ∈ windowBoxPositions S G a δ mesh, (P q).natDegree ≤ B)
    (nCap : (windowBoxPositions S G a δ mesh).card ≤ NP)
    (tagData : ∀ (i : MixedCopy m) (t : CopyTag (e := e) (N := N) (mixedLabel m i)),
      let s₀ := copyDilation (mixedLabel m i) t
      let F := (copySeed (mixedLabel m i) t).conductor
      s₀.primeFactors ⊆ S ∧ F.primeFactors ⊆ S ∧ (s₀:ℝ) ≤ L^2 ∧ F ≤ fstar ∧
        ∀ p : S, F.factorization p.val+NP ≤ K₀)
    (crt : ∀ (p : S) q, q ∈ windowBoxPositions S G a δ mesh →
      ∀ d ∈ (P q).support, d ≠ 0 →
      let H := windowBoxSize S a L δ mesh q
      d*(H/p.val^H.factorization p.val) ≡ 1 [MOD p.val^(NP+1)])
    (unique : ∀ (i j : I) (s bi bj : ℕ), 0 < bi → 0 < bj →
      bi ≤ (∏ p : S, p.val) → bj ≤ (∏ p : S, p.val) →
        index S (a i) = bi*s → index S (a j) = bj*s → i = j) :
    SlotDilationSeparates (e := e) (m := m) (N := N) (H := windowBoxSize S a L δ mesh) (P := P)
      (taggedSlotSpec (G := G) a δ mesh (fun j => grid.u j (residue j) (cell j)) regular) := by
  let u (j : I) := grid.u j (residue j) (cell j)
  let spec := taggedSlotSpec (G := G) a δ mesh u regular
  have quotient (j : I) (i : MixedCopy m)
      (q : SlotWord (e := e) (N := N) (H := windowBoxSize S a L δ mesh) (P := P) spec j i) :
      ∃ b : ℕ, 0 < b ∧ b ≤ (∏ p : S, p.val) ∧
        index S (a j) = b * copyDilation (mixedLabel m i) q.val.1 := by
    obtain ⟨smooth,cSmooth,cut,cond,budget⟩ := tagData i q.val.1
    have unit : ∀ p : S, ¬ p.val ∣ u j := by
      intro p
      by_cases reg : j ∈ regular
      · exact (grid.unit j reg (residue j) (cell j)).2.2.2 p.val p.property
      · change ¬ p.val ∣ grid.u j (residue j) (cell j)
        rw [grid.impulse j reg (residue j) (cell j)]
        exact (hs p.val p.property).not_dvd_one
    exact geometricSlotQuotient hs cover u regular j i q NP B boxCap nCap
      (fun hj => grid.impulse j hj (residue j) (cell j)) (positive j)
      smooth cSmooth budget unit crt
      (fun A d dc bad reg =>
        (grid.sieve j reg (residue j) (cell j) d dc A _
          (copyDilation_pos _ _) smooth cut).2 _ cond bad)
  intro i i' j j' x y same
  obtain ⟨b,bp,bc,bq⟩ := quotient j i x
  obtain ⟨b',bp',bc',bq'⟩ := quotient j' i' y
  exact unique j j' _ b b' bp bp' bc bc' bq (same ▸ bq')

end ArticleI.Manuscript.WindowRawArrays
