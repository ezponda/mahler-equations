import ArticleOne.I4DescensoRegular
namespace I4Descenso
open ArticleI ArticleI.Manuscript Finset Filter Real Mesh PowerSeries
open scoped Classical
noncomputable section
variable {S : Alphabet} {I : Type} {J D budget : ℕ} {ρ δ m η : ℝ}
  {N K₀ : ℕ} [NeZero N]

theorem exterior (hs : PrimeSet S) (h : Parameters S.card D ρ δ m η)
    (cat : Catalogue S budget (boxes S J)) (F : ℕ) :
    ∀ᶠ Q : ℕ in atTop, ∀ (M : Mesh S J Q δ ρ m) (G : Nodes M cat I N K₀ F)
      (a : (ZMod N)ˣ) (j : Fin (K₀+1)) (f n s t : ℕ), 0 < f → f ≤ F → f.primeFactors ⊆ S →
      coeff n (M.filterSide cat true) ≠ 0 → s ∈ Plan.allowed S (Q^2) →
      M.owner (f*s) = none → 0 < t → (∀ p : S, p.val ∣ f → ¬p.val ∣ t) →
      G.u a j*Q = n+t*s →
      Q ∣ f*s ∧ ∃ b : ℕ, 0 < b ∧ b ∣ Q ∧ s = Q/b ∧ t = b*G.u a j-(b*n)/Q ∧
        ((n = 0 ∧ b = 1) ∨ ∃ p : ℕ, 1 < p ∧ p ∣ f ∧ p ∣ b) := by
  obtain ⟨ep,em,md,_⟩ := h.bounds
  have mp := ep.trans em
  have dp := mp.trans md
  have lp : 0 < (S.card:ℝ) := by exact_mod_cast (show 0 < S.card by have := h.many; omega)
  have mesh : (S.card:ℝ)*m ≤ δ/4 := by rw [h.mesh]; apply le_of_eq; field_simp
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (windowSmallBoxDeficient S hs (3*δ/4) (exp (∑ p : S, log p.val))
      (by positivity) (exp_pos _) (F+boxes S J)),eventually_gt_atTop (1:ℕ)] with Q deficient large
  intro M G a j f n s t fp le fs nz mem outside tp unit eq
  have q : (1:ℝ) < Q := by exact_mod_cast large
  have lg : 0 < log 2 := log_pos (by norm_num)
  have pad := windowPadding_spec S hs Q δ (δ/log 2) q dp (by positivity)
    (by rw [div_mul_cancel₀ _ lg.ne'])
  obtain ⟨sp,ss⟩ := (mem_filter.mp mem).2
  have smooth : (f*s).primeFactors ⊆ S := by
    rw [Nat.primeFactors_mul fp.ne' sp.ne']
    exact union_subset fs ss
  have absent := M.spec _ (Nat.mul_pos fp sp) smooth
  rw [outside] at absent
  have mod : G.u a j*Q ≡ n [MOD s] := by
    rw [eq]
    exact (Nat.ModEq.refl n).add (show t*s ≡ 0 [MOD s] by simp [Nat.ModEq])
  have cap := Nat.le_floor (G.test a j n nz s mem mod)
  have dv : Q ∣ f*s := by
    rw [M.eq]
    apply windowExteriorRegularDivisor S hs M.a (windowPadding S Q δ) s f ⌊(Q:ℝ)^δ⌋₊ n t
      (G.u a j) sp fp smooth
    · intro p
      exact_mod_cast (Nat.floor_le (rpow_nonneg (by positivity : 0 ≤ (Q:ℝ)) δ)).trans_lt (pad p).2.2
    · intro p present
      have pos : Sum.inr ((),p) ∈ M.A := by
        rw [M.positions]
        exact inr_mem_disjSum.mpr (mem_filter.mpr ⟨mem_univ _,present⟩)
      have no := absent.1 _ pos
      rw [M.heights] at no
      exact no
    · rw [← M.eq]
      exact fun bad => (bad.not_ge ((Nat.mul_le_mul_right _ le).trans cap)).elim
    · rwa [← M.eq]
  have div : index S M.a ∣ f*n := by
    rw [← M.eq]
    have d : Q ∣ f*(n+t*s) := by rw [← eq]; exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _
    rw [mul_add,mul_left_comm f t s] at d
    exact (Nat.dvd_add_left (dvd_mul_of_dvd_right dv t)).mp d
  let A := M.A.filter (fun z => decide (Q ≤ M.H z ^ 2) = true)
  have sub : A ⊆ M.A := filter_subset _ _
  have incl := sub.trans M.positions.le
  obtain ⟨T,e,pr,sum⟩ := carry hs cat M.a (windowPadding S Q δ) (windowNearEmbedding S J ())
    M.H A ((card_le_card sub).trans M.bound) (by intro p; rw [M.heights]; rfl)
    (fun p hp => (mem_filter.mp (inr_mem_disjSum.mp (incl hp))).2)
    (fun z hz => by exact_mod_cast (show (0:ℝ) < M.H z from
      lt_of_lt_of_le (by positivity) (M.high z (sub hz)))) f fp (by
      intro z hz no
      rw [M.heights]
      cases z with
      | inl c =>
        obtain ⟨p,hp⟩ := deficient M.a _ (by rw [← M.eq])
          (smallUpper S hs J Q δ m q mp mesh c (inl_mem_disjSum.mp (incl hz)))
        have bound := (Nat.le_mul_of_pos_left (f.factorization p.val) (hs _ p.property).pos).trans
          Nat.mul_factorization_le
        refine ⟨p,?_⟩
        change (index S (smallWindowExponents S Q m (fun p => (c p).val))).factorization p.val +
          f.factorization p.val + boxes S J < M.a p
        omega
      | inr z => exact (no ⟨z.2,by cases z; rfl⟩).elim) n div nz
  have up : 0 < G.u a j := by exact_mod_cast zero_lt_one.trans_le (G.large.trans (G.bounds a j).1)
  have read := recoverWindowIndices S hs M.a (windowPadding S Q δ) e T (G.u a j) f t s up fp tp sp ss
    (fun p hp => (pr p hp).2.1) (fun p hp => (pr p hp).2.2.1) (fun p => (pad p).1)
    (fun p => G.prime a j _ p.property) unit (by rwa [← M.eq]) (by rw [← M.eq,← sum,eq])
  dsimp only at read
  rw [← M.eq,← sum] at read
  refine ⟨dv,∏ p ∈ T, p.val,prod_pos (fun p _ => (hs _ p.property).pos),?_,read.1,read.2,?_⟩
  · rw [M.eq]
    unfold index
    exact (prod_dvd_prod_of_dvd _ _ (fun p hp => dvd_pow_self _ (pr p hp).2.1.ne')).trans
      (prod_dvd_prod_of_subset _ _ _ (subset_univ T))
  rcases T.eq_empty_or_nonempty with empty|⟨p,hp⟩
  · left
    simp [empty] at sum ⊢
    exact sum
  exact Or.inr ⟨p.val,(hs _ p.property).one_lt,(pr p hp).2.2.2,dvd_prod_of_mem _ hp⟩
end
end I4Descenso
