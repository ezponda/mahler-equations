import Core.Analytic222
noncomputable section
namespace II222
open II105 II106 II107 II195 Filter
variable {K : Type} [Field K] [CharZero K] [Algebra K ℂ] [IsAlgClosed K] {q : ℕ}
structure System (K : Type) [Field K] [Algebra K ℂ] (q : ℕ) where
  hq : 2 ≤ q
  S : Finset (Lab q)
  A : Lab q → Polynomial K
  P : Polynomial K × Polynomial K
  f : PowerSeries K
  b : PowerSeries K
  eq : f = b + ∑ d ∈ S, series (by omega : 0 < q) S A f d
  rat : b * P.2.toPowerSeries = P.1.toPowerSeries
  reg : ∀ a : K, ‖algebraMap K ℂ a‖ < 1 → P.2.eval a ≠ 0
  deep : ∀ x : K, disk x → ∀ᶠ h : ℕ in atTop, AlgebraicIndependent K
    (fun z : Obs q => jets f (x^(q^h*z.1.val)) z.2)
variable (t : System K q)
theorem converges (x : K) (hx : disk x) (j : ℕ) : conv (algebraMap K ℂ x) (theta^[j] t.f) := by
  obtain ⟨H,hi⟩ := (t.deep x hx).exists
  have pq : 0 < q := lt_of_lt_of_le (by decide) t.hq
  have all (h : ℕ) (le : h ≤ H) (n : Lab q) (i : ℕ) :
      conv (algebraMap K ℂ (x^(q^h*n.val))) (theta^[i] t.f) := by
    induction le using Nat.decreasingInduction generalizing n i with
    | self =>
      apply Summable.norm
      by_contra hn
      exact hi.ne_zero (n,i) (tsum_eq_zero_of_not_summable hn)
    | of_succ h le ih =>
      let y := x^(q^h*n.val)
      have hy : disk y := power hx _ (Nat.mul_pos (pow_pos pq _) n.property.1)
      rw [t.eq,thetaAdd,thetaSum]
      have cv (d : Lab q) (m : ℕ) : atVal ((algebraMap K ℂ y)^(q*d.val)) (theta^[m] t.f)
          (jets t.f (x^(q^(h+1)*(dest n d).val)) m) := by
        have e : (algebraMap K ℂ y)^(q*d.val) = algebraMap K ℂ (x^(q^(h+1)*(dest n d).val)) := by
          unfold y dest
          simp only [map_pow,← pow_mul,pow_succ]
          ring_nf
        rw [e]
        exact ⟨ih _ _,rfl⟩
      exact ((input t.P t.b t.rat t.reg y hy i).add (atVal.sum t.S _ (fun d =>
        ∑ r ∈ Finset.range (i+1), algebraMap K ℂ (coeff (t.A d) y (q*d.val) i r) *
          jets t.f (x^(q^(h+1)*(dest n d).val)) r)
        (fun d _ => valProduct y (t.A d) i _ (Nat.mul_pos pq d.property.1).ne' _ _ (cv d)))).1
  simpa using all 0 (Nat.zero_le _) ⟨1,one_pos,Nat.coprime_one_left _⟩ j
def rows (x : K) (h : ℕ) (i : Obs q) :=
  row t.S t.A (source t.P) (x^(q^h*i.1.val)) i.1 i.2
theorem transport (x : K) (hx : disk x) (h : ℕ) (i : Obs q) :
    jets t.f (x^(q^h*i.1.val)) i.2 = rowValue (rows t x h i)
      (fun z => jets t.f (x^(q^(h+1)*z.1.val)) z.2) :=
  recurrence _ _ _ _ _ (lt_of_lt_of_le (by decide) t.hq) _ _ t.eq (converges t)
    (input t.P t.b t.rat t.reg) x hx h
end II222
