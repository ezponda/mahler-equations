import Core.Unique239
noncomputable section
namespace II239
open II232 II234 II235 II236 II237 II157 II119 II150 II106 MvPolynomial
open scoped Classical
variable {K L : Type} [Field K] [CharZero K] [NormedField L]
    {l q : ℕ} [hp : Fact l.Prime] [NormedAlgebra ℚ_[l] L]
    {j : K →+* L} {I : Type} {G : I → Type} {t : Data l q I G}

variable {C Ω A S : Type} [Field C] [Algebra (ZMod l) C] [Field Ω] [Field A] [Fintype S]
set_option maxHeartbeats 1500000 in
theorem joint (world : World C Ω A) (P Q : S → Polynomial (base l j)) (D E : Polynomial (base l j))
    (p : ∀ i, (P i).Monic) (s : ∀ i, (Q i).Monic) (d : D.Monic) (e : E.Monic)
    (pd : ∀ i, P i ∣ D) (qe : ∀ i, Q i ∣ E)
    (p0 : ∀ i, 0 < (P i).natDegree) (q0 : ∀ i, 0 < (Q i).natDegree)
    (d0 : 0 < D.natDegree) (e0 : 0 < E.natDegree) (hq : 2 ≤ q)
    (b : S → Σ i, G i) (site k : S → ℕ) (pos : ∀ i, 0 < site i)
    (Y : S → Rect D E → PowerSeries (base l j))
    (Z : ∀ i, Rect (P i) (Q i) → PowerSeries (base l j))
    (sy : ∀ i, col j D E t (b i).1 (b i).2 hq (Y i))
    (sz : ∀ i, col j (P i) (Q i) t (b i).1 (b i).2 hq (Z i))
    (n m : S → ℕ) (len : ∀ i, n i ≤ m i)
    (ai : Function.Injective (eval₂Hom world.inc (read (fun z : S × Box D E => m z.1)
      (fun z => F j world (obs _ (pos z.1) (k z.1) (Y z.1 z.2)))))) :
    Function.Injective (eval₂Hom world.inc (read (fun z : Σ i, Box (P i) (Q i) => n z.1)
      (fun z => F j world (obs _ (pos z.1) (k z.1) (Z z.1 z.2))))) := by
  let := world.inc.toAlgebra
  let U := fun z : S × Box D E => obs _ (pos z.1) (k z.1) (Y z.1 z.2)
  have gen : AlgebraicIndependent Ω (read (fun z : S × Box D E => m z.1) ((F j world) ∘ U)) := ai
  let B := Σ i, Box (P i) (Q i)
  have v (i) := Polynomial.natDegree_le_of_dvd (pd i) d.ne_zero
  have w (i) := Polynomial.natDegree_le_of_dvd (qe i) e.ne_zero
  let f : B → S × Box D E := fun b =>
    (b.1,Fin.castLE (v b.1) b.2.1,Fin.castLE (w b.1) b.2.2)
  have inj : Function.Injective f := by
    rintro ⟨i,x,y⟩ ⟨j,r,s⟩ eq
    have h : i = j := congrArg Prod.fst eq
    subst j
    have a : x.val = r.val := congrArg (fun z => z.2.1.val) eq
    have b : y.val = s.val := congrArg (fun z => z.2.2.val) eq
    rw [Fin.ext a,Fin.ext b]
  let M : B → S × Box D E → PowerSeries (base l j) := fun b z =>
    PowerSeries.C (if b.1 = z.1 then II234.project (P b.1) (Q b.1) D E b.2 z.2 else 0)

  have rep (z : B) : obs _ (pos z.1) (k z.1) (Z z.1 z.2) = ∑ a, M z a * U a := by
    rw [compareObs (p _) (s _) d e (pd _) (qe _) (p0 _) (q0 _) d0 e0 _ (sy z.1) _ (sz z.1)]
    conv_rhs => rw [Fintype.sum_prod_type]
    symm
    rw [Finset.sum_eq_single_of_mem z.1 (Finset.mem_univ _)]
    · simp [M,U,proj]
    intro i _ ne
    simp [M,Ne.symm ne]
  simp_rw [rep]
  apply II235.split (fun b : B => n b.1) (fun z : S × Box D E => m z.1) (F j world)
    U M ⟨f,inj⟩ _ (fun _ _ => const j world _) (fun b => len b.1) _ gen
  · rintro ⟨i,x⟩ ⟨j,y⟩
    by_cases h : i = j
    · subst j
      simp [M,f,minor (p i) (s i) (v i) (w i),apply_ite]
      split
      · next eq => cases eq; rfl
      · next ne => intro eq; subst y; exact ne rfl
    simp [M,f,h]
    exact fun eq => h (congrArg Sigma.fst eq)
  · intro b z hz
    by_cases h : b.1 = z.1
    · exact (len _).trans_eq (congrArg m h)
    simp [M,h] at hz

end II239
