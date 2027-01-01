import Core.Incidence
noncomputable section
namespace II108
open II106
variable {K : Type} [Field K] [CharZero K] {l q : ℕ} [Fact l.Prime]
    {I : Type} {G : I → Type} (t : Data l q I G) {N : I → Set (K × K)}
    {C L : Type} [Field C] [CharP C l] [NormedField L] [NormedAlgebra ℚ_[l] L]
theorem ratNorm (j : K →+* L) (a : ℚ) :
    ‖j (algebraMap ℚ K a)‖ = ‖(a : ℚ_[l])‖ := by
  rw [← norm_algebraMap' L (a : ℚ_[l])]
  simp [Rat.cast_def]

theorem activeOfTests (j : K →+* L) (test : tests C t)
    (perm : ∀ i, ∀ x ∈ N i, ‖j x.1‖ = 1 ∧ ‖j x.2‖ < 1) : active t N := by
  intro b d hd
  let i := b.1
  let x := b.2.val
  obtain ⟨hv,hw⟩ := perm i x b.2.property
  have hn := test.1 i
  rcases hd with h1|h1 <;> subst d
  · intro h
    have e : liftP K (t.A i) + Polynomial.C x.2 * liftP K (t.D i) = 0 := by
      simpa only [weight,if_true] using h
    have ha : red C (t.A i) = 0 := by
      apply Finset.sum_eq_zero
      intro n _
      have en := congrArg (fun p : Polynomial K => p.coeff n) e
      simp only [Polynomial.coeff_add,Polynomial.coeff_C_mul,liftP,Polynomial.coeff_map,
        Polynomial.coeff_zero] at en
      have nd : ‖j (algebraMap ℚ K ((t.D i).coeff n))‖ ≤ 1 := by
        rw [ratNorm (l := l)]
        exact Padic.norm_rat_le_one (fun h => ((Fact.out : l.Prime).dvd_iff_not_coprime.mp h)
          ((t.ok i).2.2.1 n).symm)
      have na : ‖((t.A i).coeff n : ℚ_[l])‖ < 1 := by
        rw [← ratNorm j,eq_neg_of_add_eq_zero_left en,map_neg,map_mul,norm_neg,norm_mul]
        exact (mul_le_of_le_one_right (norm_nonneg _) nd).trans_lt hw
      rw [Rat.cast_def,norm_div,Padic.norm_natCast_eq_one_iff.mpr ((t.ok i).1 n).symm,div_one] at na
      rw [(CharP.intCast_eq_zero_iff C l _).mpr (Padic.norm_intCast_lt_one_iff.mp na),
        zero_div,map_zero]
    exact hn (by rw [ha,zero_mul,zero_mul])
  · have ne := (Fact.out : l.Prime).ne_one
    have v : x.1 ≠ 0 := by intro e;rw [e,map_zero,norm_zero] at hv;exact zero_ne_one hv
    have B : t.B i ≠ 0 := by intro e; simp [e,red] at hn
    change weight t i x l ≠ 0
    simp [weight,ne,v,liftP,Polynomial.map_eq_zero,B]
