import ArticleOne.I4DescensoMinimal
namespace I4Descenso
open ArticleI.R2D1 Real MvPolynomial
noncomputable section
variable {J V T : Type*} [Fintype T]

/-- E has priority zero, regular types have their positive conductor. -/
inductive Seed where
  | E
  | regular (k f : ℕ) (positive : 0 < f) (ψ : ZMod f → ℚ)

def Seed.priority : Seed → ℕ
  | .E => 0
  | .regular _ f _ _ => f

theorem displaced {p f f₀ : ℕ} (fp : p ∣ f) (prime : p.Prime)
    (pos : 0 < f) (maximal : f ≤ f₀) {b : ℤ} (pb : (p : ℤ) ∣ b)
    (ψ : ZMod f → ℚ) (c : ℤ) :
    f/p < f₀ ∧ ∀ u v : ℤ, u ≡ v [ZMOD (↑(f/p) : ℤ)] →
      ψ ((b*u-c : ℤ) : ZMod f) = ψ ((b*v-c : ℤ) : ZMod f) :=
  ⟨lt_of_lt_of_le (Nat.div_lt_self pos prime.one_lt) maximal, displacedResidue fp pb ψ c⟩

/-- Select a scale after choosing the highest active conductor. -/
theorem chooseRow (seed : T → Seed) (I : T → Type*) [∀ t, Fintype (I t)]
    (col : ∀ t, I t → J) (c : ∀ t, ℕ → I t → ℚ)
    (P : MvPolynomial J ℚ) (band : ℕ → Prop)
    (active : ∃ t i, pderiv (col t i) P ≠ 0)
    (rank : ∀ t, Submodule.span ℚ (c t '' {q | band q}) = ⊤) :
    ∃ t q, band q ∧
      (∀ s i, pderiv (col s i) P ≠ 0 → (seed s).priority ≤ (seed t).priority) ∧
      ∑ i, c t q i • pderiv (col t i) P ≠ 0 := by
  classical
  let S := Finset.univ.filter fun t => ∃ i, pderiv (col t i) P ≠ 0
  obtain ⟨a,ha⟩ := active
  obtain ⟨t,ht,hm⟩ := S.exists_max_image (fun t => (seed t).priority)
    ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha⟩⟩
  obtain ⟨_,⟨q,hq,rfl⟩,hne⟩ := activeDerivativeRow (col t) P _ (rank t)
    (Finset.mem_filter.mp ht).2
  exact ⟨t,q,hq,fun s i hi => hm s (Finset.mem_filter.mpr ⟨Finset.mem_univ _,i,hi⟩),hne⟩

/-- Local estimates before absorption. The prefix estimate is required
only for the window actually obtained from the convolution. -/
structure Target (P : MvPolynomial J ℤ) (val : V → MvPolynomial J ℤ → ℝ)
    (height : MvPolynomial J ℤ → ℝ) (rate : V → ℝ) (C ε₀ : ℝ) where
  x : ℕ
  w : ℕ
  space : 2*w ≤ x
  L : ℝ
  Q : MvPolynomial J ℤ
  nz : Q ≠ 0
  drop : Q.totalDegree + 1 = P.totalDegree
  cost : height Q ≤ height P + L
  Z : ℕ → ℚ
  A : ℕ → ℚ
  z : V → ℝ
  a : V → ℝ
  count : ℕ
  plus : Fin count → ℕ → ℚ
  minus : Fin count → ℕ → ℚ
  conv : ∀ n, Z n = ∑ l, ∑ i ∈ Finset.range (n+1), plus l i * minus l (n-i)
  low : ∀ h ≤ w, A h = ∑ l, plus l x * minus l h
  expansion : ∀ n, x-w ≤ n → n ≤ x+w → ∀ l i, i ≤ n →
      plus l i ≠ 0 → minus l (n-i) ≠ 0 → Nonempty (Expansion x w n i)
  filterBound : ∀ v, z v ≤ exp L * val v P
  clearing : ∀ v, val v Q ≤ exp L * a v
  estimate : Window x w Z A → height P + L ≤ ε₀*w →
    (∀ v, z v ≤ exp (-rate v * (x+w : ℝ))) →
    ∀ v, a v ≤ exp (C*(height P+L) - rate v*w)

theorem Target.separation {P : MvPolynomial J ℤ} {val : V → MvPolynomial J ℤ → ℝ}
    {height : MvPolynomial J ℤ → ℝ} {rate : V → ℝ} {C ε₀ : ℝ}
    (t : Target P val height rate C ε₀) (n : ℕ) (lo : t.x-t.w ≤ n) (hi : n ≤ t.x+t.w)
    (l : Fin t.count) (i : ℕ) (hin : i ≤ n)
    (a : t.plus l i ≠ 0) (b : t.minus l (n-i) ≠ 0) : i = t.x := by
  obtain ⟨e⟩ := t.expansion n lo hi l i hin a b
  exact e.center hin hi

theorem iterate (v₀ : V) (D : ℕ) (val : V → MvPolynomial J ℤ → ℝ)
    (integer : ∀ c : ℤ, val v₀ (MvPolynomial.C c) = |(c : ℝ)|)
    (height : MvPolynomial J ℤ → ℝ) (rate : V → ℝ)
    {C ε ε₀ rmin B L : ℝ}
    (decay : ∀ v, rmin ≤ rate v) (pos : 0 < ε) (c : 0 ≤ C)
    (allow : 2*ε ≤ ε₀) (reserve : (2*C+1)*ε ≤ rmin/2)
    (entry : ℕ → ℕ) (ep : ∀ j ≤ D, 0 < entry j)
    (targets : ∀ j < D, ∀ P : MvPolynomial J ℤ, 0 < P.totalDegree → P.totalDegree ≤ D →
      ∃ t : Target P val height rate C ε₀, 2*t.x ≤ entry j ∧
        2*entry (j+1) ≤ t.w ∧ t.L ≤ L ∧ L ≤ ε*t.w ∧ B+j*L ≤ ε*t.w)
    (P : MvPolynomial J ℤ) (nz : P ≠ 0) (deg : P.totalDegree ≤ D) (size : height P ≤ B) :
    ∃ v, exp (-rate v) ^ entry 0 < val v P := by
  have rp (v : V) : 0 < rate v := by nlinarith [decay v]
  refine noSimultaneousSmallValues v₀ D val integer (fun v => exp (-rate v))
    (fun _ => exp_pos _) (fun v => exp_lt_one_iff.mpr (neg_lt_zero.mpr (rp v)))
    height (fun j => B+j*L) (fun _ => L) entry (fun j => entry (j+1)) ep
    (by intros; push_cast; exact le_of_eq (by ring)) (fun _ _ => le_rfl) ?_
    P nz deg (by simpa using size)
  intro j hj R hr hd hs hv
  obtain ⟨t,hx,hw,hl,hL,hB⟩ := targets j hj R hr hd
  refine ⟨t.Q,t.nz,by have := t.drop; omega,t.cost.trans (add_le_add le_rfl hl),?_⟩
  have win := collect t.x t.w t.Z t.A t.plus t.minus t.conv t.low t.separation
  have bound := uniformStep rate t.z t.a (fun v => val v t.Q) (x := t.x) (w := t.w)
    decay pos c allow reserve (hs.trans hB) (hl.trans hL) (t.estimate win) t.clearing
  intro v
  have inp (u : V) : t.z u ≤ exp t.L * exp (-rate u * (2*t.x : ℝ)) := by
    refine (t.filterBound u).trans (mul_le_mul_of_nonneg_left ((hv u).trans ?_) (exp_pos _).le)
    rw [← exp_nat_mul, exp_le_exp]
    have h : 2*(t.x:ℝ) ≤ entry j := by exact_mod_cast hx
    nlinarith [mul_le_mul_of_nonneg_left h (rp u).le]
  apply (bound inp t.space v).trans
  rw [← exp_nat_mul, exp_le_exp]
  have h : 2*(entry (j+1):ℝ) ≤ t.w := by exact_mod_cast hw
  nlinarith [mul_le_mul_of_nonneg_left h (rp v).le]
end
end I4Descenso
