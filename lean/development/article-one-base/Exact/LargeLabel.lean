import Exact.PeriodRotation

/-! A primitive coefficient below the resonant level survives projection.
The witness includes the collected coefficient, not a summand of it. -/
noncomputable section
namespace ArticleI
open PowerSeries Finset
variable {p n h d t k : ℕ} {u : Series} {I : Type} [Fintype I]

def largeLabel (d h : ℕ) (u : Series) :=
  ∃ (s : ℕ) (a : Option Label) (c : K), h < s ∧ ¬d ∣ s ∧ c ≠ 0 ∧
    u - c • V s (basisSeed a) ∈ avoids s a

theorem multiplesAvoid {s : ℕ} (a : Option Label) (hd : 0 < d) (nd : ¬ d ∣ s)
    (hu : u ∈ seedSpace) : V d u ∈ avoids s a := by
  induction hu using Submodule.span_induction with
  | mem f h =>
    obtain ⟨e,he,b,rfl⟩ := h
    exact Submodule.subset_span ⟨d*e,Nat.mul_pos hd he,b,
      Or.inl (fun eq => nd ⟨e,eq.symm⟩),Vcompose hd.ne' he.ne' _⟩
  | zero => simp [Vexpand hd.ne']
  | add x y _ _ hx hy =>
    rw [Vexpand hd.ne',map_add,← Vexpand,← Vexpand]
    exact Submodule.add_mem _ hx hy
  | smul a x _ hx =>
    rw [Vexpand hd.ne',map_smul,← Vexpand]
    exact Submodule.smul_mem _ a hx

theorem largeSurvives (hp : p.Prime) (hu : u ∈ seedSpace) (edge : largeLabel (p^n) h u) :
    omitMultiples (p^n) u ∉ seedBound h := by
  obtain ⟨s,a,c,lt,nd,nz,away⟩ := edge
  intro small
  have v : omitMultiples (p^n) u ∈ avoids s a := by
    apply Submodule.span_mono _ small
    rintro _ ⟨e,he,b,le,rfl⟩
    exact ⟨e,he,b,Or.inl (ne_of_lt (lt_of_le_of_lt le lt)),rfl⟩
  have m := multiplesAvoid a (pow_pos hp.pos n) nd (downPower hp hu n)
  have w := (avoids s a).sub_mem ((avoids s a).add_mem v m) away
  rw [omitMultiples,sub_add_cancel,sub_sub_cancel] at w
  exact primitiveSpot (by omega : 0 < s) a
    (by simpa [inv_smul_smul₀ nz] using (avoids s a).smul_mem c⁻¹ w)

theorem constantTail (hp : p.Prime) {g : Rot p}
    (prim : IsPrimitiveRoot (rootVal p g) (p^n)) (ht : 0 < t) (dv : p^n ∣ t) (le : t ≤ h)
    {f : I → Series} (mem : ∀ i, f i ∈ seedSpace)
    (edge : ∀ c : I → K, (∃ i, c i ≠ 0) → largeLabel (p^n) h (∑ i, c i • f i))
    (c : I → K)
    (tail : ∀ l > h, ∑ i, c i * coeff l (periodFactor t k * increment (f i) g) = 0) :
    ∀ i, c i = 0 := by
  intro i
  by_contra v
  apply largeSurvives hp (Submodule.sum_mem _ (fun j _ => seedSpace.smul_mem _ (mem j)))
    (edge c ⟨i,v⟩)
  apply periodRecover (k:=k) (pow_pos hp.pos _) prim dv ht le
  intro l hl
  rw [increment,map_sum,← sum_sub_distrib,mul_sum,map_sum]
  refine Eq.trans ?_ (tail l hl)
  apply sum_congr rfl
  intro j _
  rw [map_smul,← smul_sub,mul_smul_comm,map_smul,smul_eq_mul,increment]

end ArticleI
