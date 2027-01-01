import Core.Monic234
noncomputable section
namespace II235
open II232 WittVector
open scoped Classical
variable {K A I J R : Type} [Field K] [CommRing A] [Nontrivial A] [Algebra K A]
    {l : ℕ} [Fact l.Prime] [Fintype J] [Fintype I] [CommRing R]
theorem shorter (n m : I → ℕ) (u : I → WittVector l A)
    (le : ∀ i, n i ≤ m i) (ai : AlgebraicIndependent K (read m u)) :
    AlgebraicIndependent K (read n u) := by
  let f : Ix n → Ix m := fun i => ⟨i.1,Fin.castLE (le i.1) i.2⟩
  have inj : Function.Injective f := by
    rintro ⟨i,x⟩ ⟨j,y⟩ eq
    have e : i = j := congrArg Sigma.fst eq
    subst j
    have h : x.val = y.val := congrArg (fun z : Ix m => z.2.val) eq
    rw [Fin.ext h]
  exact ai.comp f inj
theorem split (n : I → ℕ) (m : J → ℕ) (F : R →+* WittVector l A)
    (u : J → R) (a : I → J → R) (e : I ↪ J)
    (minor : ∀ i k, a i (e k) = if i = k then 1 else 0)
    (lift : ∀ i j, ∃ w : WittVector l K, F (a i j) = WittVector.map (algebraMap K A) w)
    (len : ∀ i, n i ≤ m (e i))
    (enough : ∀ i j, a i j ≠ 0 → n i ≤ m j)
    (ai : AlgebraicIndependent K (read m (F ∘ u))) :
    AlgebraicIndependent K (read n (fun i => F (∑ j, a i j * u j))) := by
  let B := {j : J // j ∉ Set.range e}
  let E : I ⊕ B ≃ J := (Equiv.sumCongr (Equiv.ofInjective e e.injective)
    (Equiv.refl B)).trans (Equiv.sumCompl (· ∈ Set.range e))
  let r : B → ℕ := fun b => m b.val
  have full : AlgebraicIndependent K (read (m ∘ E) (F ∘ (u ∘ E))) := by
    let g : Ix (m ∘ E) → Ix m := fun z => ⟨E z.1,z.2⟩
    have inj : Function.Injective g := by
      rintro ⟨i,x⟩ ⟨j,y⟩ eq
      have h : i = j := E.injective (congrArg Sigma.fst eq)
      subst j
      have v : x.val = y.val := congrArg (fun z : Ix m => z.2.val) eq
      rw [Fin.ext v]
    exact ai.comp g inj
  have light := shorter (big n r) (m ∘ E) _ (by
    rintro (i|b)
    · exact len i
    exact le_rfl) full
  choose c hc using lift
  have res := integral n r (fun i (b : B) => c i b.val) F (u ∘ E)
    (fun i (b : B) => a i b.val) (fun i b => hc i b.val)
    (fun i b => enough i b.val) light
  have eq (i : I) : ∑ j, a i j * u j =
      (u ∘ E) (.inl i) + ∑ b : B, a i b.val * (u ∘ E) (.inr b) := by
    rw [← Equiv.sum_comp E (fun j => a i j * u j), Fintype.sum_sum_type]
    change (∑ k, a i (e k) * u (e k)) + _ = _
    simp [minor,ite_mul]
    <;> rfl
  simp_rw [eq]
  exact res
open II234 Polynomial
theorem blocks [IsDomain R] (P Q : I → R[X]) (D E : R[X])
    (p : ∀ i, (P i).Monic) (q : ∀ i, (Q i).Monic) (d : D.Monic) (e : E.Monic)
    (pd : ∀ i, P i ∣ D) (qe : ∀ i, Q i ∣ E)
    (F : PowerSeries R →+* WittVector l A)
    (lift : ∀ a : R, ∃ w : WittVector l K,
      F (PowerSeries.C a) = WittVector.map (algebraMap K A) w)
    (n m : I → ℕ) (len : ∀ i, n i ≤ m i) (u : I → ℕ → R[X][X])
    (ai : AlgebraicIndependent K (read (fun b : I × Box D E => m b.1)
      (fun b => F (column D E (u b.1) b.2)))) :
    AlgebraicIndependent K (read (fun b : Σ i, Box (P i) (Q i) => n b.1)
      (fun b => F (column (P b.1) (Q b.1) (u b.1) b.2))) := by
  let B := Σ i, Box (P i) (Q i)
  have v (i) := natDegree_le_of_dvd (pd i) d.ne_zero
  have w (i) := natDegree_le_of_dvd (qe i) e.ne_zero
  let f : B → I × Box D E := fun b =>
    (b.1,Fin.castLE (v b.1) b.2.1,Fin.castLE (w b.1) b.2.2)
  have inj : Function.Injective f := by
    rintro ⟨i,x,y⟩ ⟨j,r,s⟩ eq
    have h : i = j := congrArg Prod.fst eq
    subst j
    have a : x.val = r.val := congrArg (fun z => z.2.1.val) eq
    have b : y.val = s.val := congrArg (fun z => z.2.2.val) eq
    rw [Fin.ext a,Fin.ext b]
  let M : B → I × Box D E → PowerSeries R := fun b z =>
    PowerSeries.C (if b.1 = z.1 then project (P b.1) (Q b.1) D E b.2 z.2 else 0)
  have rep (b : B) : column (P b.1) (Q b.1) (u b.1) b.2 =
      ∑ z : I × Box D E, M b z * column D E (u z.1) z.2 := by
    rw [columns (p _) (q _) d e (pd _) (qe _)]
    conv_rhs => rw [Fintype.sum_prod_type]
    symm
    rw [Finset.sum_eq_single_of_mem b.1 (Finset.mem_univ _)]
    · simp [M]
    intro i _ ne
    simp [M,Ne.symm ne]
  simp_rw [rep]
  apply split (fun b : B => n b.1) (fun z : I × Box D E => m z.1) F
    (fun z => column D E (u z.1) z.2) M ⟨f,inj⟩ _ (fun _ _ => lift _) (fun b => len b.1) _ ai
  · rintro ⟨i,x⟩ ⟨j,y⟩
    by_cases h : i = j
    · subst j
      simp [M,f,minor (p i) (q i) (v i) (w i),apply_ite]
      split
      · next eq => cases eq; rfl
      · next ne => intro eq; subst y; exact ne rfl
    simp [M,f,h]
    exact fun eq => h (congrArg Sigma.fst eq)
  · intro b z hz
    by_cases h : b.1 = z.1
    · exact (len _).trans_eq (congrArg m h)
    simp [M,h] at hz
end II235
