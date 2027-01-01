import Exact.FastTest

/-! The quantitative hypothesis below involves only the rational
increments. The degree and support of the test polynomial are absent. -/
noncomputable section
namespace ArticleI
open MvPolynomial Finset
open scoped Classical
variable {Y I : Type} [Fintype I] [Fintype Y] {y : Y → Series} {x : I → Series}
variable {h d e p n : ℕ} {P : GermPoly I}

def positiveStep (p : ℕ) (y : Y → Series) (x : I → Series) :=
  ∀ L : ℕ, ∃ B N : ℕ, ∀ h : ℕ, N ≤ h → ∃ (g : Rot p) (D E : Series),
    clearsAt g y (h+1) D ∧ clearsAt g x (B*(h+1)) E ∧
    rowTestZ (L*(h+1)) (fun i => increment (x i) g)

omit [Fintype I] [Fintype Y] in
theorem rowRaise {H : ℕ} [Fintype I] (t : rowTestZ H x) (le : h ≤ H) : rowTestZ h x := by
  have up {u : Series} (s : shortZ h u) : shortZ H u := by
    obtain ⟨A,a,rfl⟩ := s
    exact ⟨A,a.trans le,rfl⟩
  exact fun A b c z => t A b (fun i => up (c i)) (up z)

omit [Fintype I] [Fintype Y] in
theorem rotatePrecision (g : Rot p) {u : Series} (e : u ∈ precision n) :
    rotate g u ∈ precision n := by
  apply Ideal.mem_span_singleton.mpr
  apply PowerSeries.X_pow_dvd_iff.mpr
  intro i hi
  change PowerSeries.coeff i (PowerSeries.rescale _ _) = 0
  rw [PowerSeries.coeff_rescale,PowerSeries.X_pow_dvd_iff.mp
    (Ideal.mem_span_singleton.mp e) i hi,mul_zero]

omit [Fintype I] [Fintype Y] in
theorem crossPrecision (g : Rot p) (m : I →₀ ℕ) (u : Series)
    (e : eval x P ∈ precision n) :
    eval x (C u * crossTwist g x P m) ∈ precision n := by
  rw [crossTwist,map_mul,map_sub,map_mul,map_mul,twistValue]
  exact Ideal.mul_mem_left _ _ ((precision n).sub_mem
    (Ideal.mul_mem_left _ _ (rotatePrecision g e)) (Ideal.mul_mem_left _ _ e))

omit [Fintype Y] in
theorem topCard (P : GermPoly I) (d : ℕ) :
    (topSet d P).card ≤ Fintype.card (I → Fin (d+1)) := by
  let f (m : topSet d P) (i : I) : Fin (d+1) :=
    ⟨m.val i,by
      have t := (mem_filter.mp m.property).2
      rw [Finsupp.degree_eq_sum] at t
      have := single_le_sum (f:=fun i => m.val i) (fun _ _ => Nat.zero_le _) (mem_univ i)
      omega⟩
  have inj : Function.Injective f := by
    intro m t eq
    exact Subtype.ext (Finsupp.ext (fun i => congrArg Fin.val (congrFun eq i)))
  simpa using Fintype.card_le_of_injective f inj

theorem positiveReplacement (hp : p.Prime) (fy : ∀ j, y j ∈ fixedMod p)
    (li : LinearIndependent K (cl ∘ y)) (fx : ∀ i, x i ∈ fixedMod p)
    (step : positiveStep p y x) (d e : ℕ) :
    ∃ B : ℕ, ∀ h n : ℕ, ∀ P : GermPoly I, limited (d+1) P → priced y h e P →
      (topSet (d+1) P).Nonempty → eval x P ∈ precision n →
      ∃ (H : ℕ) (Q : GermPoly I), H+1 ≤ B*(h+1) ∧ Q ≠ 0 ∧ limited (d+1) Q ∧
        priced y H (e+e) Q ∧ (topSet (d+1) Q).card < (topSet (d+1) P).card ∧
        eval x Q ∈ precision n := by
  obtain ⟨b,N,choose⟩ := step (2+e)
  refine ⟨(3+e+b*(d+1))*(N+1),?_⟩
  intro h n P bd pr active v
  obtain ⟨g,D,E,slow,fast,test⟩ := choose (h+N) (by omega)
  obtain ⟨m,hm⟩ := active
  have ne := crossNonzero hp fy li fx slow (rowRaise test (by nlinarith)) pr bd hm
  let u := D^e * E^(d+1)
  have nz : u ≠ 0 := mul_ne_zero (pow_ne_zero _ slow.1) (pow_ne_zero _ fast.1)
  refine ⟨_,C u * crossTwist g x P m,?_,mul_ne_zero (C_ne_zero.mpr nz) ne,
    clearLimited (crossLimited g x bd) _,crossCost pr bd slow fast m,
    lt_of_le_of_lt (card_le_card (clearTop _ _ _)) (crossSmaller g x bd hm),crossPrecision g m u v⟩
  rw [mul_assoc (3+e+b*(d+1))]
  apply le_trans _ (Nat.mul_le_mul_left _ (show h+N+1 ≤ (N+1)*(h+1) by nlinarith))
  ring_nf
  omega
end ArticleI
