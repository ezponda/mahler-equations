import Core.Eval230
noncomputable section
namespace II230
open II105 II106 II107 II195 II222 II228 II229 Finset Filter
open scoped Classical
variable {K : Type} [Field K] [CharZero K] [Algebra K ℂ] [IsAlgClosed K]
    {q m M : ℕ} (a : Alphabet K q m M)

theorem entry (x t : K) (h j : ℕ) (d : Lab q) (i : ℕ) :
    (R a x t h j).2 (d,i) = if d.val ∈ (merged a h).support ∧ i ≤ j then
      II222.coeff (merged a h d.val) x (q^h*d.val) j i else 0 := by
  have E (n : ℕ) (hn : n ∈ (merged a h).support) : label q n = d ↔ n = d.val := by
    rw [← Subtype.val_inj, ok a h n hn]
  have F : (R a x t h j).2 (d,i) = ∑ n ∈ (merged a h).support, ∑ k ∈ range (j+1),
      if n = d.val ∧ k = i then II222.coeff (merged a h n) x (q^h*n) j k else 0 := by
    simp [R,coordinate,Prod.snd_sum,Finsupp.finsetSum_apply,Finsupp.single_apply,mul_ite]
    apply sum_congr rfl
    intro n hn
    simp [E n hn]
  rw [F]
  simp [ite_and]

set_option maxHeartbeats 1500000 in
theorem direct (P : Polynomial K × Polynomial K) (f b : PowerSeries K)
    (eq : f = b + ∑ d ∈ a.S, (a.A d).toPowerSeries * sub (q*d) f)
    (rat : b * P.2.toPowerSeries = P.1.toPowerSeries)
    (reg : ∀ z : K, ‖algebraMap K ℂ z‖ < 1 → P.2.eval z ≠ 0)
    (x : K) (hx : disk x) (nz : a.A m ≠ 0) (H : ℕ) (bound : Bound a H)
    (G : Polynomial K) (gcd : ∀ D, D ∣ G ↔ ∀ n, D ∣ merged a H n)
    (deep : ∀ᶠ h in atTop, AlgebraicIndependent K (T f x q h)) :
    let e := G.rootMultiplicity x
    (IsAlgebraic K (jets f x 0) ↔ G.IsRoot x) ∧
    (∀ j, IsAlgebraic K (jets f x j) ↔ j < e) ∧
    (∀ h, H ≤ h → ∀ j, j < e → jets f x j = algebraMap K ℂ (off a P x h j)) ∧
    AlgebraicIndependent K (fun i => jets f x (e+i)) := by
  intro e
  have ng : G ≠ 0 := by
    intro z
    have d := (gcd G).mp dvd_rfl (m^H)
    rw [z,zero_dvd_iff] at d
    exact minimum a nz H d
  have nx : x ≠ 0 := by
    intro z
    have p := hx.1
    simp [z] at p
  have lo (h : ℕ) (hh : H ≤ h) : low x e (merged a h) :=
    (stable a x hx H bound h hh e).mpr ((gcd _).mp (Polynomial.pow_rootMultiplicity_dvd G x))
  have vanish (h : ℕ) (hh : H ≤ h) (j : ℕ) (t : K) (d : Lab q) (i : ℕ)
      (lt : j-i < e) : (R a x t h j).2 (d,i) = 0 := by
    rw [entry]
    split
    · next cond =>
        have np := Finsupp.mem_support_iff.mp cond.1
        have le := (Polynomial.le_rootMultiplicity_iff np).mpr (lo h hh d.val)
        have z := not_ne_iff.mp (mt (II226.leading _ x nx np _ (lt.le.trans le)).mp (lt.trans_le le).ne)
        simp [II222.coeff,z]
    · rfl
  obtain ⟨h,hh,ai⟩ := ((eventually_ge_atTop H).and deep).exists
  have bad : ¬ low x (e+1) (merged a h) := by
    rw [stable a x hx H bound h hh]
    exact fun l => Polynomial.pow_rootMultiplicity_not_dvd ng x ((gcd _).mpr l)
  unfold low at bad
  push Not at bad
  obtain ⟨n,hn⟩ := bad
  have np : merged a h n ≠ 0 := by intro z; simp [z] at hn
  have mem := Finsupp.mem_support_iff.mpr np
  have ord : (merged a h n).rootMultiplicity x = e :=
    le_antisymm (Nat.le_of_not_gt (fun gt => hn ((Polynomial.le_rootMultiplicity_iff np).mp gt)))
      ((Polynomial.le_rootMultiplicity_iff np).mpr (lo h hh n))
  have value := evaluate a P f b eq rat reg x hx h
  have tail : AlgebraicIndependent K (fun i => jets f x (e+i)) := by
    simp_rw [fun j => value j ai]
    apply II195.affine (fun i => R a x (off a P x h (e+i)) h (e+i)) _ _ ai
    intro S hn
    obtain ⟨j,hj,top⟩ := exists_max_image S id hn
    refine ⟨j,hj,(label q n,j),?_,?_⟩
    · rw [entry,ok a h n mem,if_pos ⟨mem,by omega⟩,II222.coeff,Nat.add_sub_cancel]
      have p := Nat.mul_pos (pow_pos a.pq h) (valid a h n mem).1
      exact mul_ne_zero (mul_ne_zero (by exact_mod_cast (Nat.choose_pos (by omega : j ≤ e+j)).ne')
        (pow_ne_zero _ (by exact_mod_cast p.ne'))) ((II226.leading _ x nx np e ord.ge).mpr ord.symm)
    intro k hk ne
    have le : k ≤ j := top _ hk
    by_contra neq
    by_cases sm : j ≤ e+k
    · exact ne (vanish h hh (e+k) _ _ j (by omega))
    rw [entry,if_neg (fun c => sm c.2)] at ne
    contradiction
  have early (j : ℕ) (hj : j < e) : jets f x j = algebraMap K ℂ (off a P x h j) := by
    have z : (R a x (off a P x h j) h j).2 = 0 := by
      ext ⟨d,i⟩
      exact vanish h hh j _ d i (by omega)
    rw [value j ai,rowValue,z]
    simp [R,coordinate,Prod.fst_sum]
  have alg (j : ℕ) : IsAlgebraic K (jets f x j) ↔ j < e := by
    constructor
    · intro hj
      by_contra! hle
      exact tail.transcendental (j-e) (by rwa [Nat.add_sub_of_le hle])
    · intro hj
      rw [early _ hj]
      exact isAlgebraic_algebraMap _
  refine ⟨(alg 0).trans ?_,alg,?_,tail⟩
  · change 1 ≤ G.rootMultiplicity x ↔ G.IsRoot x
    rw [Polynomial.le_rootMultiplicity_iff ng,pow_one,Polynomial.dvd_iff_isRoot]
  intro r hr j hj
  have fixed (u : ℕ) (hu : H ≤ u) : off a P x u j = off a P x H j := by
    induction hu with
    | refl => rfl
    | @step u hu ih =>
      unfold off at *
      rw [sum_range_succ,ih]
      apply add_eq_left.mpr
      apply sum_eq_zero
      intro b hb
      apply sum_eq_zero
      intro i hi
      have z := vanish u hu j 0 (label q b) i (by omega)
      rw [entry,ok a u b hb,if_pos ⟨hb,by simpa using hi⟩] at z
      rw [z,zero_mul]
  rw [early j hj,fixed h hh,fixed r hr]
end II230
