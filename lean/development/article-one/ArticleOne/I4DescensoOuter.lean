import ArticleOne.I4DescensoInterior
namespace I4Descenso
open ArticleI ArticleI.Manuscript Finset Filter Real Mesh PowerSeries Plan
open scoped Classical
noncomputable section
variable {S : Alphabet} {I : Type} {J D budget Q : ℕ} {ρ δ m η : ℝ}

def outer (M : Mesh S J Q δ ρ m) (f : ℕ) :=
  (allowed S (Q^2)).filter (fun s => M.owner (f*s) = none)

theorem mainOuter (hs : PrimeSet S) (h : Parameters S.card D ρ δ m η) (J : ℕ) :
    ∀ᶠ Q : ℕ in atTop, Q.primeFactors ⊆ S → ∀ M : Mesh S J Q δ ρ m,
      ∀ f : ℕ, 0 < f → f.primeFactors ⊆ S → Q ∈ outer M f := by
  obtain ⟨ep,em,md,_⟩ := h.bounds
  have mp := ep.trans em
  have dp := mp.trans md
  have lp : 0 < (S.card:ℝ) := by exact_mod_cast (show 0 < S.card by have := h.many; omega)
  have mesh : (S.card:ℝ)*m ≤ δ/4 := by rw [h.mesh]; apply le_of_eq; field_simp
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (windowSmallBoxDeficient S hs (3*δ/4) (exp (∑ p : S, log p.val))
      (by positivity) (exp_pos _) 0),eventually_gt_atTop (1:ℕ)] with Q deficient large
  intro sm M f fp fs
  have qp := zero_lt_one.trans large
  have q : (1:ℝ) < Q := by exact_mod_cast large
  have le : Q ≤ Q^2 := by rw [sq]; exact Nat.le_mul_of_pos_left _ qp
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (by omega),qp,sm⟩,?_⟩
  have spec := M.spec _ (Nat.mul_pos fp qp) (by
    rw [Nat.primeFactors_mul fp.ne' qp.ne']; exact union_subset fs sm)
  cases eq : M.owner (f*Q) with
  | none => rfl
  | some z =>
    rw [eq] at spec
    have mem := M.positions.le spec.1
    have pos : 0 < M.H z := by
      exact_mod_cast (show (0:ℝ) < M.H z from lt_of_lt_of_le (by positivity) (M.high z spec.1))
    have vd := (Nat.factorization_le_iff_dvd qp.ne' pos.ne').mpr
      ((dvd_mul_left Q f).trans spec.2.1)
    rw [M.heights] at vd
    have val (p : S) := (Finsupp.le_def.mp vd) p.val
    have v (p : S) : Q.factorization p.val = M.a p := (congrArg (fun q : ℕ => q.factorization p.val) M.eq).trans (indexFactor hs M.a p)
    simp only [v] at val
    cases z with
    | inl c =>
      obtain ⟨p,hp⟩ := deficient M.a _ (by rw [← M.eq])
        (smallUpper S hs J Q δ m q mp mesh c (inl_mem_disjSum.mp mem))
      exact (hp.not_ge (val p)).elim
    | inr z =>
      have hp : 0 < M.a z.2 := (mem_filter.mp (inr_mem_disjSum.mp mem)).2
      have bad := val z.2
      simp only [windowBoxSize,nearWindowBox_factorization S hs,ite_true] at bad
      omega

theorem outerSum (hs : PrimeSet S) (h : Parameters S.card D ρ δ m η)
    (cat : Catalogue S budget (boxes S J)) (L : Columns S I) :
    ∀ᶠ Q : ℕ in atTop, ∀ (M : Mesh S J Q δ ρ m) (u : ℕ), (Q:ℝ)^ρ ≤ u → (u:ℝ) ≤ 2*(Q:ℝ)^ρ →
      ∀ i, L.f i ≠ 0 → L.order i+1 ≤ budget →
      coeff (u*Q) (M.filterSide cat true * M.plus L i) =
      ∑ s ∈ outer M (L.f i), ∑ n ∈ range (Q^2+1), coeff n (M.filterSide cat true) *
        coeff (u*Q-n) (periodic s (L.order i) (L.psi i s)) := by
  have rp := h.bounds.2.2.2.2.2.2
  filter_upwards [interior hs h cat,tendsto_natCast_atTop_atTop.eventually
    (absorb (show ρ < 1 by linarith) 2)] with Q clear big
  intro M u low high i fi cap
  rw [rpow_one] at big
  have ub : u ≤ Q := by exact_mod_cast high.trans big
  have bound : u*Q ≤ Q^2 := by rw [sq]; exact Nat.mul_le_mul_right _ ub
  let T := (allowed S (Q^2)).filter (M.pos L i)
  let Y := fun s => periodic s (L.order i) (L.psi i s)
  have trunc : Low (Q^2) (M.plus L i) (∑ s ∈ T, Y s) := by
    intro n hn
    rw [Mesh.plus,coeff_mk,map_sum]
    simp only [inputSeed,fi,ite_false]
    apply sum_subset (filter_subset_filter _ (filter_subset_filter _ (range_mono (by omega))))
    intro s hs no
    by_contra nz
    obtain ⟨dv,ne⟩ := periodicSupport nz
    exact no (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr
      (Nat.lt_succ_of_le (Nat.le_of_dvd (Nat.pos_of_ne_zero ne) dv)),(mem_filter.mp
        (mem_filter.mp hs).1).2⟩,(mem_filter.mp hs).2⟩)
  let W₀ := M.filterSide cat true
  rw [(Low.mul (show Low (Q^2) W₀ W₀ from fun _ _ => rfl) trunc) _ bound,mul_sum,map_sum]
  have sub : outer M (L.f i) ⊆ T := by
    intro s hs
    obtain ⟨mem,none⟩ := mem_filter.mp hs
    exact mem_filter.mpr ⟨mem,by simp [Mesh.pos,fi,none]⟩
  rw [← sum_subset sub (f := fun s => coeff (u*Q) (W₀ * Y s)) (by
    intro s hs no
    obtain ⟨mem,side⟩ := mem_filter.mp hs
    have sp := (mem_filter.mp mem).2.1
    have spec := M.spec _ (Nat.mul_pos (Nat.pos_of_ne_zero fi) sp) (by
      rw [Nat.primeFactors_mul fi sp.ne']; exact union_subset (L.supported i) (mem_filter.mp mem).2.2)
    cases eq : M.owner (L.f i*s) with
    | none => exact (no (mem_filter.mpr ⟨mem,eq⟩)).elim
    | some j =>
      rw [eq] at spec
      simp only [Mesh.pos,fi,ite_false,eq] at side
      exact clear M u low j spec.1 side _ _ _ _ sp spec.2.1 (L.per i s) cap)]
  apply sum_congr rfl
  intro s _
  rw [coeff_mul,Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  apply sum_subset (range_mono (Nat.succ_le_succ bound))
  intro n _ no
  have z : u*Q-n = 0 := by simp at no; omega
  simp only [z,Y,periodic,coeff_mk]; simp
end
end I4Descenso
