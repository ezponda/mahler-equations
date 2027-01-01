import Core.Order196
noncomputable section
namespace II196
open Filter II105 Finset PowerSeries
open scoped Classical
variable {K E B V : Type} [Field K] [Field E] [Algebra K E] [AddCommMonoid V]
    {q m M H : ℕ}

theorem profile (x : K) (z : PowerSeries K) (hz : z.constantCoeff = x)
    (hu : coeff 1 z ≠ 0) (P : B → Polynomial K)
    (G : Polynomial K) (ng : G ≠ 0)
    (gcd : ∀ Q : Polynomial K, Q ∣ G ↔ ∀ b, Q ∣ P b)
    (f : ℕ → E) (terminal : ℕ → B × ℕ → E)
    (deep : ∀ᶠ h in atTop, AlgebraicIndependent K (terminal h))
    (R : ℕ → ℕ → AffineRow K (B × ℕ))
    (value : ∀ h j, f j = rowValue (R h j) (terminal h))
    (C : ℕ → B → ℕ → K)
    (atH : ∀ b i, C H b i = coeff i (Polynomial.aeval z (P b)))
    (shape : ∀ h j b i, (R h j).2 (b,i) ≠ 0 ↔ i ≤ j ∧ C h b (j-i) ≠ 0)
    (run : ∀ j, ∃ T : II191.Run V q m M, T.Control H ∧
      ∀ h, T.S h = ∅ ↔ (R h j).2 = 0) :
    let e := G.rootMultiplicity x
    (IsAlgebraic K (f 0) ↔ G.eval x = 0) ∧
    (∀ i, IsAlgebraic K (f i) ↔ i < e) ∧
    (∀ i < e, f i = algebraMap K E (R H i).1) ∧
    AlgebraicIndependent K (fun i : ℕ => f (e+i)) := by
  intro e
  obtain ⟨low,b,hb⟩ := leading x z hz hu P G ng gcd
  have dies (j : ℕ) (hj : j < e) : (R H j).2 = 0 := by
    ext ⟨d,i⟩
    change _ = 0
    by_contra h
    obtain ⟨_,bad⟩ := (shape H j d i).mp h
    exact bad ((atH d _).trans (low d _ (lt_of_le_of_lt (Nat.sub_le _ _) hj)))
  have offset (j : ℕ) (hj : j < e) : f j = algebraMap K E (R H j).1 := by
    rw [value H j,rowValue,dies j hj]
    simp
  obtain ⟨h,hh,ai⟩ := ((eventually_ge_atTop H).and deep).exists
  have stable (j : ℕ) : (R h j).2 = 0 ↔ (R H j).2 = 0 := by
    obtain ⟨T,ctl,t⟩ := run j
    rw [← t,← t,T.theorem61 ctl h hh]
  have early (d : B) (i : ℕ) (hi : i < e) : C h d i = 0 := by
    by_contra he
    have H' := (shape h i d 0).mpr ⟨Nat.zero_le _,by simpa using he⟩
    rw [(stable i).mpr (dies i hi)] at H'
    exact H' rfl
  have nz : (R H e).2 (b,0) ≠ 0 :=
    (shape H e b 0).mpr ⟨Nat.zero_le _,by rw [Nat.sub_zero,atH];exact hb⟩
  have live : (R h e).2 ≠ 0 := fun Z => nz (by rw [(stable e).mp Z];rfl)
  obtain ⟨⟨d,i⟩,hd⟩ := Finsupp.support_nonempty_iff.mpr live
  obtain ⟨ile,ne⟩ := (shape _ _ _ _).mp (Finsupp.mem_support_iff.mp hd)
  have iz : i = 0 := by
    by_contra hi
    exact ne (early d _ (by omega))
  subst i
  rw [Nat.sub_zero] at ne
  have tail : AlgebraicIndependent K (fun i : ℕ => f (e+i)) := by
    simp_rw [value h]
    apply II195.affine (fun i => R h (e+i)) _ _ ai
    intro S hn
    obtain ⟨j,hj,top⟩ := exists_max_image S id hn
    refine ⟨j,hj,(d,j),(shape h (e+j) d j).mpr ⟨by omega,by simpa using ne⟩,?_⟩
    intro a ha H'
    obtain ⟨_,na⟩ := (shape h (e+a) d j).mp H'
    have le : a ≤ j := top _ ha
    by_contra hn
    exact na (early _ _ (by omega))
  have alg (j : ℕ) : IsAlgebraic K (f j) ↔ j < e := by
    constructor
    · intro hj
      by_contra! hle
      exact tail.transcendental (j-e) (by rwa [Nat.add_sub_of_le hle])
    · intro hj
      rw [offset _ hj]
      exact isAlgebraic_algebraMap _
  refine ⟨(alg 0).trans ?_,alg,offset,tail⟩
  change 1 ≤ G.rootMultiplicity x ↔ Polynomial.IsRoot G x
  rw [Polynomial.le_rootMultiplicity_iff ng,pow_one,Polynomial.dvd_iff_isRoot]
end II196
