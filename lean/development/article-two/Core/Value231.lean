import Core.Direct230
noncomputable section
namespace II230
open II105 II106 II107 II195 II222 II228 II229 Finset Filter
open scoped Classical
variable {K : Type} [Field K] [CharZero K] [Algebra K ℂ] [IsAlgClosed K]
    {q m M : ℕ} (a : Alphabet K q m M)

def V (x t : K) (h : ℕ) : AffineRow K (Lab q) :=
  (t,0) + ∑ n ∈ (merged a h).support, (merged a h n).eval x • coordinate (label q n)
theorem get (x t : K) (h : ℕ) (d : Lab q) :
    (V a x t h).2 d = (merged a h d.val).eval x := by
  have E (n : ℕ) (hn : n ∈ (merged a h).support) : label q n = d ↔ n = d.val := by
    rw [← Subtype.val_inj, ok a h n hn]
  simp [V,coordinate,Prod.snd_sum,Finsupp.finsetSum_apply,Finsupp.single_apply,mul_ite]
  rw [sum_eq_single d.val]
  · by_cases hn : d.val ∈ (merged a h).support
    · simp [E _ hn]
    simp [Finsupp.notMem_support_iff.mp hn]
  · intro n hn ne
    simp [E n hn,ne]
  · intro hn
    simp [Finsupp.notMem_support_iff.mp hn]
set_option maxHeartbeats 1500000 in
theorem valueOnly (P : Polynomial K × Polynomial K) (f b : PowerSeries K)
    (eq : f = b + ∑ d ∈ a.S, (a.A d).toPowerSeries * sub (q*d) f)
    (rat : b * P.2.toPowerSeries = P.1.toPowerSeries)
    (reg : ∀ z : K, ‖algebraMap K ℂ z‖ < 1 → P.2.eval z ≠ 0)
    (x : K) (hx : disk x) (nz : a.A m ≠ 0) (H : ℕ) (bound : Bound a H)
    (G : Polynomial K) (gcd : ∀ D, D ∣ G ↔ ∀ n, D ∣ merged a H n)
    (deep : ∀ᶠ h in atTop, AlgebraicIndependent K (fun d : Lab q => T f x q h (d,0))) :
    (IsAlgebraic K (jets f x 0) ↔ G.IsRoot x) ∧
    (G.IsRoot x → jets f x 0 = algebraMap K ℂ (off a P x H 0)) := by
  obtain ⟨h,hh,ai⟩ := ((eventually_ge_atTop H).and deep).exists
  let t := off a P x h 0
  let y (d : Lab q) := T f x q h (d,0)
  have val : jets f x 0 = rowValue (V a x t h) y := by
    unfold jets
    conv_lhs => rw [expansion a f b eq h]
    rw [thetaAdd,V,sum_add_row,sum_rows]
    apply (show ∀ {w : ℂ} {F : PowerSeries K} {v}, atVal w F v → ev w F = v from fun h => h.2)
    apply atVal.add
    · simp only [t,offset,off,rowValue,Finsupp.sum_zero_index,add_zero,map_sum,map_mul,thetaSum,total]
      apply atVal.sum
      intro r _
      apply atVal.sum
      intro n hn
      have p := Nat.mul_pos (pow_pos a.pq r) (valid a r n hn).1
      rw [sub,dif_pos p.ne']
      apply valProduct
      intro i
      rw [← map_pow]
      exact input P b rat reg _ (power hx _ p) _
    rw [total,thetaSum]
    apply atVal.sum
    intro n hn
    have p := Nat.mul_pos (pow_pos a.pq h) (valid a h n hn).1
    rw [scalar_row,coordinateValue,sub,dif_pos p.ne']
    apply (atVal.poly x _).mul
    apply atVal.expandAt
    rw [← map_pow]
    have cv : conv (algebraMap K ℂ (x^(q^h*(label q n).val))) f := by
      apply Summable.norm
      by_contra ht
      exact ai.ne_zero (label q n) (tsum_eq_zero_of_not_summable ht)
    simp only [y,T,ok a h n hn] at cv ⊢
    exact ⟨cv,rfl⟩
  have criterion (u : ℕ) (hu : H ≤ u) : G.IsRoot x ↔ ∀ n, (merged a u n).eval x = 0 := by
    rw [← Polynomial.dvd_iff_isRoot,gcd]
    simpa [low,Polynomial.dvd_iff_isRoot,Polynomial.IsRoot] using (stable a x hx H bound u hu 1).symm
  have early (z : G.IsRoot x) : jets f x 0 = algebraMap K ℂ (off a P x H 0) := by
    have zero : (V a x t h).2 = 0 := by
      ext d
      rw [get]
      exact (criterion h hh).mp z _
    have fixed (u : ℕ) (hu : H ≤ u) : off a P x u 0 = off a P x H 0 := by
      induction hu with
      | refl => rfl
      | @step u hu ih =>
        unfold off at *
        rw [sum_range_succ,ih]
        simp [II222.coeff,(criterion u hu).mp z]
    rw [val,rowValue,zero]
    simp [V,coordinate,Prod.fst_sum,t,fixed h hh]
  refine ⟨⟨?_,fun z => by rw [early z];exact isAlgebraic_algebraMap _⟩,early⟩
  intro alg
  by_contra bad
  rw [criterion h hh] at bad
  push Not at bad
  obtain ⟨n,hn⟩ := bad
  have mem : n ∈ (merged a h).support := Finsupp.mem_support_iff.mpr (by intro z;simp [z] at hn)
  have ind : AlgebraicIndependent K (fun _ : Unit => rowValue (V a x t h) y) := by
    apply II195.affine (fun _ => V a x t h) _ _ ai
    intro S hnS
    obtain ⟨u,hu⟩ := hnS
    refine ⟨u,hu,label q n,?_,fun _ _ _ => Subsingleton.elim _ _⟩
    rwa [get,ok a h n mem]
  rw [val] at alg
  exact ind.transcendental () alg
end II230
