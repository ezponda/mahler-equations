import WindowActualIsolation
import RayWindowCoordinates

/-! The series given by the atom and ray reductions supply the
uniform tag data used by the Taylor window. Enlarging the alphabet
keeps the fixed ray direction distinct from its initial dilations. -/
noncomputable section
namespace ArticleI.Manuscript.WindowRawArrays
open scoped Classical
open Finset ArticleI.LabelledCoefficients

private structure RayFactors (f : Series) where
  q : ℕ
  qbig : 2 ≤ q
  U : RowRing q.primeFactors
  J : Type
  finite : Fintype J
  c : J → K
  d : J → ℕ
  label : J → IntegralSeedLabel
  positive : ∀ j, 0 < d j
  powers : ∀ a, MvPowerSeries.coeff a U ≠ 0 → ∃ k : ℕ, index q.primeFactors a = q^k
  read : ∀ n : ℕ, PowerSeries.coeff n f =
    ∑ j ∈ @Finset.univ J finite, c j *
      ∑ a ∈ operatorTerms (fun _ hp => Nat.prime_of_mem_primeFactors hp) n,
        MvPowerSeries.coeff a U * PowerSeries.coeff n (V (index q.primeFactors a*d j) (label j).series)

private theorem RayFactors.exists_of_ray {f : Series} (z : PowerSeries.constantCoeff f = 0)
    (r : rayEquation f) : Nonempty (RayFactors f) := by
  obtain ⟨q,hq,v,P,U,J,fJ,c,d,label,eq,_,_,hp,powers,read⟩ := rayWindowCoordinates z r
  exact ⟨⟨q,hq,U,J,fJ,c,d,label,hp,fun a nz => (powers a nz).imp fun k h => h.2,read⟩⟩

private def RayFactors.expansion {f : Series} (r : RayFactors f) : WindowFactorExpansion f := by
  letI := r.finite
  let h : PrimeSet r.q.primeFactors := fun _ hp => Nat.prime_of_mem_primeFactors hp
  exact
    { Tag := r.J × (r.q.primeFactors →₀ ℕ)
      terms := fun n => univ ×ˢ operatorTerms h n
      smooth := fun t => index r.q.primeFactors t.2
      initial := fun t => r.d t.1
      seed := fun t => r.label t.1
      scalar := fun t => r.c t.1*MvPowerSeries.coeff t.2 r.U
      smoothPositive := fun _ => indexPos h _
      initialPositive := fun t => r.positive t.1
      read := fun n => by
        rw [r.read n,sum_product]
        simp only [mul_sum,mul_assoc] }

private theorem RayFactors.shape {f : Series} (r : RayFactors f) (n : ℕ) (t : r.expansion.Tag) :
    t ∈ r.expansion.terms n ↔ r.expansion.smooth t ≤ n := by
  let := r.finite
  change t ∈ (univ : Finset r.J) ×ˢ operatorTerms _ n ↔ index r.q.primeFactors t.2 ≤ n
  exact ⟨fun h => (operatorTerms_mem _ n _).mp (mem_product.mp h).2,
    fun h => mem_product.mpr ⟨mem_univ _,(operatorTerms_mem _ n _).mpr h⟩⟩

private theorem RayFactors.power {f : Series} (r : RayFactors f) (t : r.expansion.Tag)
    (nz : r.expansion.scalar t ≠ 0) : ∃ k : ℕ, r.expansion.smooth t = r.q^k :=
  r.powers t.2 (right_ne_zero_of_mul nz)

private def combineExpansions {X Y : Type} {x : X → Series} {y : Y → Series}
    (l : ∀ i, WindowFactorExpansion (x i)) (r : ∀ j, WindowFactorExpansion (y j)) :
    ∀ t, WindowFactorExpansion (Sum.elim x y t)
  | .inl i => l i
  | .inr j => r j

/-- All fixed tags, conductor bounds, order bounds, and ray directions
are selected before the polynomial truncation and the sample radius.
The actual mixed rows and their independence in each seed fibre are
retained for common-scale matrix selection. -/
theorem atomRayWindowFactors {S : Alphabet} (hs : PrimeSet S) {X Y : Type}
    [Fintype X] [Fintype Y] (D : MvPolynomial S ℚ)
    (unit : MvPolynomial.constantCoeff (rationalOp D) = 1)
    (x : X → Series) (y : Y → Series)
    (atom : ∀ i, atomSolution D (x i)) (indep : LinearIndependent K (rayClass ∘ x))
    (yz : ∀ j, PowerSeries.constantCoeff (y j) = 0) (ray : ∀ j, rayEquation (y j)) :
    ∃ (T : Alphabet) (_ht : PrimeSet T), S ⊆ T ∧
      ∃ (Q : MvPolynomial T ℚ) (label : X → IntegralSeedLabel)
        (B : X → RowRing T) (a : X → T →₀ ℕ) (v : Y → T →₀ ℕ)
        (F A k₀ : ℕ) (e : ∀ j, WindowFactorExpansion (Sum.elim x y j)),
      MvPolynomial.constantCoeff (rationalOp Q) = 1 ∧
      (∀ i, (rationalOp Q : RowRing T) * B i = (Manuscript.rayMonomial T (a i) : MvPolynomial T K)) ∧
      (∀ l : IntegralSeedLabel,
        LinearIndependent K (fun i : {i // label i = l} => (rayOperators T).mkQ (B i.val))) ∧
      (∀ j, v j ≠ 0) ∧ 0 < F ∧ 1 ≤ A ∧
      (∀ N, WindowTagSupports e N v F A) ∧
      (∀ j n t, t ∈ (e j).terms n ↔ (e j).smooth t ≤ n) ∧
      (∀ j t, ((e j).seed t).order ≤ k₀) ∧
      (∀ i, ∃ E : (e (.inl i)).Tag ≃ (T →₀ ℕ),
        (∀ t, (e (.inl i)).seed t = label i ∧ (e (.inl i)).initial t = 1 ∧
          (e (.inl i)).smooth t = index T (E t) ∧
          (e (.inl i)).scalar t = MvPowerSeries.coeff (E t) (B i))) := by
  let r (j : Y) := Classical.choice (RayFactors.exists_of_ray (yz j) (ray j))
  let cols := (univ : Finset Y).biUnion fun j =>
    letI := (r j).finite
    (univ : Finset (r j).J).biUnion fun k =>
      ((r j).d k).primeFactors ∪ ((r j).label k).conductor.primeFactors
  let extra := ((univ : Finset Y).biUnion fun j => (r j).q.primeFactors) ∪ cols
  have ep : PrimeSet extra := by
    intro p hp
    rcases mem_union.mp hp with base|col
    · obtain ⟨j,_,mem⟩ := mem_biUnion.mp base
      exact Nat.prime_of_mem_primeFactors mem
    · obtain ⟨j,_,mem⟩ := mem_biUnion.mp col
      obtain ⟨t,_,c⟩ := mem_biUnion.mp mem
      exact (mem_union.mp c).elim Nat.prime_of_mem_primeFactors Nat.prime_of_mem_primeFactors
  obtain ⟨T,ht,st,et,Q,label,B,a,u,cs,den,read,li⟩ :=
    atomBandFamily hs extra ep D unit x atom indep
  have bases (j : Y) : (r j).q.primeFactors ⊆ T := fun _ hp =>
    et (mem_union_left _ (mem_biUnion.mpr ⟨j,mem_univ j,hp⟩))
  have seeds (j : Y) (t : (r j).J) :
      ((r j).d t).primeFactors ∪ ((r j).label t).conductor.primeFactors ⊆ T := by
    intro p hp
    exact et (mem_union_right _ (mem_biUnion.mpr ⟨j,mem_univ _,mem_biUnion.mpr ⟨t,@mem_univ _ (r j).finite t,hp⟩⟩))
  choose v hv using fun j => indexCovers ht (show 0 < (r j).q from zero_lt_two.trans_le (r j).qbig) (bases j)
  have transport (i : X) {f : Series} (equality : operateRow ht (B i) (label i).series = f) :
      let E : WindowFactorExpansion f := equality ▸ mixedFactorExpansion ht (B i) (label i)
      (∃ bij : E.Tag ≃ (T →₀ ℕ), ∀ t, E.seed t = label i ∧ E.initial t = 1 ∧
        E.smooth t = index T (bij t) ∧ E.scalar t = MvPowerSeries.coeff (bij t) (B i)) ∧
      (∀ n t, t ∈ E.terms n ↔ E.smooth t ≤ n) := by
    subst f
    exact ⟨⟨Equiv.refl _,fun _ => ⟨rfl,rfl,rfl,rfl⟩⟩,mixedFactorExpansion_shape ht (B i) (label i)⟩
  let l (i : X) : WindowFactorExpansion (x i) := (read i) ▸ mixedFactorExpansion ht (B i) (label i)
  have lh (i : X) := (transport i (read i)).1
  have ls (i : X) := (transport i (read i)).2
  let e := combineExpansions l (fun j => (r j).expansion)
  let info (k : IntegralSeedLabel → ℕ) :=
    ((univ : Finset X).image fun i => k (label i)) ∪
      (univ : Finset Y).biUnion (fun j =>
        letI := (r j).finite
        (univ : Finset (r j).J).image fun t => k ((r j).label t))
  let F := (info IntegralSeedLabel.conductor).sup id + 1
  let k₀ := (info IntegralSeedLabel.order).sup id
  let A := ((univ : Finset Y).biUnion fun j =>
    letI := (r j).finite
    (univ : Finset (r j).J).image (r j).d).sup id + 1
  have baseCap (k : IntegralSeedLabel → ℕ) (i : X) : k (label i) ≤ (info k).sup id :=
    le_sup (f := id) (mem_union_left _ (mem_image_of_mem _ (mem_univ i)))
  have rayCap (k : IntegralSeedLabel → ℕ) (j : Y) (t : (r j).J) :
      k ((r j).label t) ≤ (info k).sup id :=
    le_sup (f := id) (mem_union_right _ (mem_biUnion.mpr
      ⟨j,mem_univ _,mem_image_of_mem _ (@mem_univ _ (r j).finite t)⟩))
  refine ⟨T,ht,st,Q,label,B,a,v,F,A,k₀,e,u,den,li,?_,Nat.succ_pos _,Nat.succ_le_succ (Nat.zero_le _),
    ?_,?_,?_,lh⟩
  · intro j hz
    have eq := hv j
    rw [hz,show index T 0 = 1 by simp [index]] at eq
    have := (r j).qbig
    omega
  · intro N
    constructor
    · intro t j _
      cases t with
      | inl i =>
        obtain ⟨E,h⟩ := lh i
        change ((l i).smooth j*(l i).initial j).primeFactors ⊆ T
        rw [(h j).2.1,(h j).2.2.1,mul_one]
        exact smoothIndexPrimeFactors T ht _
      | inr i =>
        change (index (r i).q.primeFactors j.2*(r i).d j.1).primeFactors ⊆ T
        have h : PrimeSet (r i).q.primeFactors := fun _ hp => Nat.prime_of_mem_primeFactors hp
        rw [Nat.primeFactors_mul (indexPos h _).ne' ((r i).positive _).ne']
        exact union_subset ((smoothIndexPrimeFactors _ h _).trans (bases i))
          (subset_union_left.trans (seeds i j.1))
    · intro t j _
      cases t with
      | inl i =>
        obtain ⟨_,h⟩ := lh i
        change ((l i).seed j).conductor.primeFactors ⊆ T ∧ ((l i).seed j).conductor ≤ F
        rw [(h j).1]
        exact ⟨cs i,(baseCap _ i).trans (Nat.le_succ _)⟩
      | inr i =>
        exact ⟨subset_union_right.trans (seeds i j.1),
          (rayCap IntegralSeedLabel.conductor i j.1).trans (Nat.le_succ _)⟩
    · intro i j _
      change (r i).d j.1 ≤ A
      exact (le_sup (f := id) (mem_biUnion.mpr ⟨i,mem_univ _,mem_image_of_mem _ (@mem_univ _ (r i).finite j.1)⟩)).trans
        (Nat.le_succ _)
    · intro i j _ nz
      obtain ⟨k,h⟩ := (r i).power j nz
      exact ⟨k,h.trans (by rw [indexDirectionPower,hv])⟩
  · intro j n t
    cases j with
    | inl i => exact ls i n t
    | inr i => exact (r i).shape n t
  · intro j t
    cases j with
    | inl i =>
      obtain ⟨_,h⟩ := lh i
      change ((l i).seed t).order ≤ k₀
      rw [(h t).1]
      exact baseCap _ _
    | inr i => exact rayCap IntegralSeedLabel.order i t.1

end ArticleI.Manuscript.WindowRawArrays
