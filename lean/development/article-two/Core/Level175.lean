import Core.Defs175
noncomputable section
namespace II175
open II106 II174
variable {C : Type} [Field C] {q j : ℕ}

theorem levelOne (q : ℕ) : Level q 0 (1 : Cˣ) := by
  simp [Level]

theorem levelZero {y : Cˣ} (h : Level q 0 y) : y = 1 := by
  simpa using h.1

theorem levelDown {y : Cˣ} (h : Level q (j+1) y) : Level q j (y^q) := by
  constructor
  · rw [← pow_mul,← pow_succ']; exact h.1
  · intro k hk
    rw [← pow_mul,← pow_succ']; exact h.2 _ (by omega)

theorem levelUp {x y : Cˣ} (h : Level q j x) (hj : 0 < j) (e : y^q = x) :
    Level q (j+1) y := by
  constructor
  · rw [pow_succ',pow_mul,e,h.1]
  · intro k hk
    cases k with
    | zero =>
      intro he
      simp only [pow_zero,pow_one] at he
      apply h.2 0 hj
      rw [← e,he,one_pow,one_pow]
    | succ k =>
      rw [pow_succ',pow_mul,e]; exact h.2 _ (by omega)

theorem aboveLevel [IsAlgClosed C] (hq : 0 < q)
    {x : Cˣ} (h : Level q j x) (hj : 0 < j) :
    ∃ y : Cˣ, Level q (j+1) y ∧ y^q = x := by
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq (x : C) hq
  have n : z ≠ 0 := by
    intro e
    rw [e,zero_pow hq.ne'] at hz
    exact x.ne_zero hz.symm
  let y := Units.mk0 z n
  have e : y^q = x := Units.ext (by simpa [y] using hz)
  exact ⟨y,levelUp h hj e,e⟩

theorem noHighPole [IsAlgClosed C] (hq : 0 < q)
    (j : ℕ) (f : RatFunc C)
    (step : ∀ k, max 1 j ≤ k → ∀ x, Level q k x → Pole f x →
      ∀ y, Level q (k+1) y → y^q = x → ord f y < ord f x) :
    ∀ k, max 1 j ≤ k → ∀ x, Level q k x → ¬ Pole f x := by
  classical
  intro k hk x hx h
  let S := (ord f).support.filter (fun y => ∃ k, max 1 j ≤ k ∧ Level q k y ∧ Pole f y)
  have mem (y : Cˣ) (r) (hr : max 1 j ≤ r) (hy : Level q r y) (p : Pole f y) :
      y ∈ S := Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr (ne_of_lt p),r,hr,hy,p⟩
  obtain ⟨z,hz,low⟩ := Finset.exists_min_image S (ord f) ⟨x,mem x k hk hx h⟩
  obtain ⟨r,hr,hz',p⟩ := (Finset.mem_filter.mp hz).2
  obtain ⟨y,hy,eq⟩ := aboveLevel hq hz' (by omega)
  have lt := step r hr z hz' p y hy eq
  exact lt.not_ge (low y (mem y (r+1) (by omega) hy (lt.trans p)))
end II175
