import ArticleOne.I4DescensoExterior
namespace I4Descenso
open ArticleI ArticleI.Manuscript Finset Filter Real Mesh PowerSeries
open scoped Classical
noncomputable section
variable {S : Alphabet} {I : Type} {J D budget : ℕ} {ρ δ m η : ℝ}
  {N K₀ : ℕ} [NeZero N]

theorem affine (hs : PrimeSet S) (h : Parameters S.card D ρ δ m η)
    (cat : Catalogue S budget (boxes S J)) (F : ℕ) :
    ∀ᶠ Q : ℕ in atTop, ∀ (M : Mesh S J Q δ ρ m) (G : Nodes M cat I N K₀ F)
      (f n s : ℕ), 0 < f → f ≤ F → f.primeFactors ⊆ S →
      coeff n (M.filterSide cat true) ≠ 0 → s ∈ Plan.allowed S (Q^2) →
      M.owner (f*s) = none →
      (∃ a j t, 0 < t ∧ (∀ p : S, p.val ∣ f → ¬p.val ∣ t) ∧ G.u a j*Q = n+t*s) →
      ∃ b c : ℕ, Q = b*s ∧ n = c*s ∧
        (∀ a j, c < b*G.u a j ∧ G.u a j*Q-n = (b*G.u a j-c)*s) ∧
        ((n = 0 ∧ b = 1 ∧ c = 0) ∨ ∃ p : ℕ, 1 < p ∧ p ∣ f ∧ p ∣ b) := by
  filter_upwards [exterior (I := I) (N := N) (K₀ := K₀) hs h cat F,ceiling hs h cat]
    with Q recover small
  intro M G f n s fp le fs nz mem outside some
  obtain ⟨a,j,t,tp,cop,eq⟩ := some
  obtain ⟨_,b,_,dv,sb,_,why⟩ := recover M G a j f n s t fp le fs nz mem outside tp cop eq
  have qb : Q = b*s := by rw [sb,Nat.mul_div_cancel' dv]
  have nd : s ∣ n := by
    apply (Nat.dvd_add_left (dvd_mul_left s t)).mp
    rw [← eq,congrArg (G.u a j * ·) qb]
    exact dvd_mul_of_dvd_right (dvd_mul_left s b) _
  let c := n/s
  have nc : n = c*s := (Nat.div_mul_cancel nd).symm
  refine ⟨b,c,qb,nc,?_,?_⟩
  · intro r l
    have low := (G.bounds r l).1
    have lt : n < G.u r l*Q := by
      exact_mod_cast (small M n nz).trans_le (mul_le_mul_of_nonneg_right low (Nat.cast_nonneg Q))
    have rewrite : G.u r l*Q = b*G.u r l*s := by rw [congrArg (G.u r l * ·) qb]; ac_rfl
    rw [rewrite,nc] at lt ⊢
    exact ⟨Nat.lt_of_mul_lt_mul_right lt,(Nat.sub_mul _ _ _).symm⟩
  rcases why with ⟨zero,one⟩|bad
  · exact Or.inl ⟨zero,one,by simp [c,zero]⟩
  exact Or.inr bad
end
end I4Descenso
