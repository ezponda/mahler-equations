import CandidateII.Mixed.WireValue
import CandidateII.Mixed.ConstField
import CandidateII.Mixed.RatPoles

/-!
# Genericity of the constant system at level zero (Article II, Lemma `mixed:diffgen`)

The level-zero coordinates of the constant system are indexed by `M × Fin r`: a constant
site `m i` and a position `j`. Their rows are `a_j Y_{m,j} + b_j Y_{m,j}^ℓ + Y_{m,j-1}`.

* `const_relation_false`: the relation of Lemma 5.9 on these coordinates is impossible
  (the whole proof of Lemma 5.10 after the reduction).
* `const_zero_generic`: Lemma 5.10 at level zero.

The hypotheses on a site are `q ∤ m` and `ℓ ∤ m`, as printed; `(m,q) = 1` is not used.
The weights `a_j, b_j` may be any nonzero constants.
-/

set_option autoImplicit false

noncomputable section
namespace CandidateII.Mixed

open Polynomial II131 II140 II155 II174 II106

/-- The predecessor in a chain of length `r`. -/
def cpar {M : Type} {r : ℕ} (i : M × Fin r) : Option (M × Fin r) :=
  if h : 0 < i.2.val then some (i.1, ⟨i.2.val - 1, by omega⟩) else none

theorem cpar_some {M : Type} {r : ℕ} {i k : M × Fin r} (h : cpar i = some k) :
    k.1 = i.1 ∧ i.2.val = k.2.val + 1 := by
  unfold cpar at h
  split at h
  · cases h
    exact ⟨rfl, by simp only; omega⟩
  · cases h

theorem cpar_self {M : Type} {r : ℕ} (i : M × Fin r) : cpar i ≠ some i := by
  intro h
  have := (cpar_some h).2
  omega

variable {𝕜 : Type} [Field 𝕜] [IsAlgClosed 𝕜] {l q : ℕ} [hp : Fact l.Prime] [CharP 𝕜 l]
  [CharP (O 𝕜) l]

section Coefficients
variable (w : Setup 𝕜 q)

omit [IsAlgClosed 𝕜] [CharP 𝕜 l] in
/-- A coefficient of an additive polynomial `Q` with lowest term at `z`: `λ = a^z`. -/
theorem lam_of_low {Q : (O 𝕜)[X]} (aQ : AdditiveEval Q) (Q0 : Q ≠ 0) (lam mu : O 𝕜) (a b : 𝕜)
    (cst : ∀ n, ∃ c, Q.coeff n = w.world.c c)
    (e : Q.comp (block l (w.world.c a) (w.world.c b)) = (block l lam mu).comp (Q.map w.σ.toRingHom)) :
    ∃ n : ℕ, lam = w.world.c (a ^ n) := by
  let z := Q.support.min' (support_nonempty.mpr Q0)
  have hz : z ∈ Q.support := Finset.min'_mem _ _
  have nz := mem_support_iff.mp hz
  have pos : 0 < z := by
    rcases Nat.eq_zero_or_pos z with h | h
    · rw [h] at nz
      exact absurd (additive_coeff_zero aQ) nz
    · exact h
  have low (j : ℕ) (hj : j < z) : Q.coeff j = 0 := by
    by_contra h
    exact hj.not_ge (Finset.min'_le _ _ (mem_support_iff.mpr h))
  have h := II140.first (p := l) Q 0 w.σ (w.world.c a) (w.world.c b) 0 lam mu aQ
    (by simpa using e) z pos low
  obtain ⟨c, hc⟩ := cst z
  have fx : w.σ (w.world.c c) = w.world.c c := w.world.fix c
  rw [coeff_zero, zero_mul, add_zero, hc, fx, mul_comm] at h
  refine ⟨z, ?_⟩
  rw [map_pow]
  exact (mul_right_cancel₀ (hc ▸ nz) h).symm

omit [IsAlgClosed 𝕜] [CharP 𝕜 l] in
/-- The top term of a monic additive polynomial: `μ = b^D`. -/
theorem mu_of_top {Q : (O 𝕜)[X]} (aQ : AdditiveEval Q) (mQ : Q.Monic) (lam mu : O 𝕜) (a b : 𝕜)
    (e : Q.comp (block l (w.world.c a) (w.world.c b)) = (block l lam mu).comp (Q.map w.σ.toRingHom)) :
    ∃ n : ℕ, mu = w.world.c (b ^ n) := by
  have dpos : 0 < Q.natDegree := by
    rcases Nat.eq_zero_or_pos Q.natDegree with h | h
    · have h1 := additive_coeff_zero aQ
      rw [← h] at h1
      exact absurd (mQ.coeff_natDegree.symm.trans h1) one_ne_zero
    · exact h
  have h := II140.read (p := l) Q 0 w.σ (w.world.c a) (w.world.c b) 0 lam mu aQ
    (by simpa using e) (l * Q.natDegree)
  have top : Q.coeff (l * Q.natDegree) = 0 := by
    apply coeff_eq_zero_of_natDegree_lt
    have := hp.out.two_le
    nlinarith
  rw [ite_eq_left (dvd_mul_right _ _), ite_eq_left (dvd_mul_right _ _), Nat.mul_div_cancel_left _ hp.out.pos,
    top, mQ.coeff_natDegree] at h
  refine ⟨Q.natDegree, ?_⟩
  simpa using h.symm

end Coefficients

variable [Algebra (ZMod l) 𝕜] [Algebra.IsAlgebraic (ZMod l) 𝕜]

/-- `Θ_{0,1}(x^m)` in `Ω`. -/
def thetaO (w : Setup 𝕜 q) (m : ℕ) : O 𝕜 := rho w 1 Nat.one_pos (thetaRat 𝕜 m)

variable (w : Setup 𝕜 q) {M : Type} [Fintype M] (m : M → ℕ) {r : ℕ} (a b : Fin r → 𝕜)

/-- The free term of the constant system at level zero. -/
def cfree (i : M × Fin r) : O 𝕜 := if i.2.val = 0 then thetaO w (m i.1) else 0

set_option maxHeartbeats 800000 in
/-- The case where the last component at some active site is monic. -/
theorem const_relation_monic (unitq : (q : 𝕜) ≠ 0)
    (minj : Function.Injective m) (mq : ∀ i, ¬ q ∣ m i) (mc : ∀ i, (m i : 𝕜) ≠ 0)
    (ha : ∀ j, a j ≠ 0) (hb : ∀ j, b j ≠ 0)
    (R : M × Fin r → (O 𝕜)[X]) (add : ∀ i, AdditiveEval (R i)) (lam mu : O 𝕜)
    (axis : ∀ i, (R i).comp (block l (w.world.c (a i.2)) (w.world.c (b i.2))) +
        nextComp (fun _ => 1) cpar R i = (block l lam mu).comp ((R i).map w.σ.toRingHom))
    (i0 : M × Fin r) (mon : (R i0).Monic) (last : nextComp (fun _ => 1) cpar R i0 = 0)
    (Y : M × Fin r → PowerSeries 𝕜)
    (sol : ∀ i, inc 𝕜 (cfree w m i) + rows l (inc 𝕜 ∘ fun i => w.world.c (a i.2))
      (inc 𝕜 ∘ fun i => w.world.c (b i.2)) (inc 𝕜 ∘ fun _ => 1) cpar
        (w.a.τ ∘ fun i => ps 𝕜 (Y i)) i = ps 𝕜 (Y i))
    (s : O 𝕜) (hs : ∑ i, (R i).eval₂ (inc 𝕜) (ps 𝕜 (Y i)) = inc 𝕜 s) : False := by
  classical
  have l2 := hp.out.two_le
  have axis0 := axis i0
  rw [last, add_zero] at axis0
  -- the roots of the last component are constant
  let B : 𝕜[X] := block l (a i0.2) (b i0.2)
  have hB : 1 ≤ B.natDegree := by
    have : (C (a i0.2) * X + C (b i0.2) * X ^ l : 𝕜[X]).natDegree = l := by
      rw [natDegree_add_eq_right_of_natDegree_lt]
      · exact natDegree_C_mul_X_pow _ _ (hb _)
      · rw [natDegree_C_mul_X_pow _ _ (hb _)]
        exact lt_of_le_of_lt (natDegree_C_mul_le _ _) (natDegree_X_le.trans_lt hp.out.one_lt)
    change 1 ≤ (C (a i0.2) * X + C (b i0.2) * X ^ l : 𝕜[X]).natDegree
    omega
  have rootc : ∀ t ∈ {t | (R i0).eval t = 0}, ∃ c, t = w.world.c c := by
    refine finite_stable_constant w unitq B hB _ ?_ ?_
    · refine ((R i0).roots.toFinset.finite_toSet).subset fun t ht => ?_
      rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots mon.ne_zero]
      exact ht
    · intro t ht
      have h := congrArg (Polynomial.eval (w.σ t)) axis0
      have h0 : ((R i0).map w.σ.toRingHom).eval (w.σ t) = 0 := by
        have h1 := hom_eval₂ (R i0) (RingHom.id _) w.σ.toRingHom t
        rw [RingHom.comp_id] at h1
        rw [eval_map]
        refine h1.symm.trans ?_
        change w.σ ((R i0).eval t) = 0
        rw [show (R i0).eval t = 0 from ht, map_zero]
      rw [eval_comp, eval_comp, h0] at h
      change (R i0).eval (B.eval₂ w.world.c (w.σ t)) = 0
      simpa [B, block, eval₂_add, eval₂_mul, eval₂_pow, hp.out.ne_zero] using h
  have cst0 : ∀ n, ∃ c, (R i0).coeff n = w.world.c c := by
    have hl := (IsAlgClosed.splits (R i0)).mem_lift_of_roots_mem_range mon w.world.c (by
      intro t ht
      obtain ⟨c, hc⟩ := rootc t (mem_roots mon.ne_zero |>.mp ht)
      exact ⟨c, hc.symm⟩)
    intro n
    obtain ⟨c, hc⟩ := (lifts_iff_coeff_lifts (R i0)).mp hl n
    exact ⟨c, hc.symm⟩
  obtain ⟨z, hz⟩ := lam_of_low w (add i0) mon.ne_zero lam mu _ _ cst0 axis0
  obtain ⟨d, hd⟩ := mu_of_top w (add i0) mon lam mu _ _ axis0
  set lc := a i0.2 ^ z with hlc
  set mc' := b i0.2 ^ d with hmc
  have lc0 : lc ≠ 0 := pow_ne_zero _ (ha _)
  have mc0 : mc' ≠ 0 := pow_ne_zero _ (hb _)
  -- every component is over C
  have all : ∀ k, ∀ i : M × Fin r, r ≤ i.2.val + k → ∀ n, ∃ c, (R i).coeff n = w.world.c c := by
    intro k
    induction k with
    | zero => intro i hi; exact absurd i.2.isLt (by omega)
    | succ k ih =>
      intro i hi n
      have F : ∀ n, ∃ c, (∑ k ∈ Finset.univ.filter (fun k => cpar k = some i), R k).coeff n =
          w.world.c c := by
        intro n
        rw [finsetSum_coeff]
        have : ∀ k ∈ Finset.univ.filter (fun k => cpar k = some i), ∃ c, (R k).coeff n = w.world.c c := by
          intro k hk
          have := (cpar_some (Finset.mem_filter.mp hk).2).2
          exact ih k (by omega) n
        choose! f hf using this
        exact ⟨∑ k ∈ Finset.univ.filter (fun k => cpar k = some i), f k, by
          rw [map_sum]; exact Finset.sum_congr rfl hf⟩
      have ax : (R i).comp (block l (w.world.c (a i.2)) (w.world.c (b i.2))) +
          (∑ k ∈ Finset.univ.filter (fun k => cpar k = some i), R k).comp (C 1 * X) =
          (block l lam mu).comp ((R i).map w.σ.toRingHom) := by
        rw [← axis i, nextComp_eq, C_1, one_mul, comp_X]
        congr 1
        exact Finset.sum_congr rfl fun k _ => by rw [comp_X]
      induction n using Nat.strong_induction_on with
      | _ n ihn =>
        rcases Nat.eq_zero_or_pos n with rfl | npos
        · exact ⟨0, by rw [additive_coeff_zero (add i), map_zero]⟩
        have h := II140.read (p := l) (R i) _ w.σ _ _ 1 lam mu (add i) ax n
        obtain ⟨f, hf⟩ := F n
        have hprev : ∃ g, (if l ∣ n then (R i).coeff (n / l) else 0) = w.world.c g := by
          split
          · exact ihn _ (Nat.div_lt_self npos l2)
          · exact ⟨0, (map_zero _).symm⟩
        obtain ⟨g, hg⟩ := hprev
        have hg1 : (if l ∣ n then (R i).coeff (n / l) * w.world.c (b i.2) ^ (n / l) else 0) =
            w.world.c (g * b i.2 ^ (n / l)) := by
          rw [map_mul, map_pow, ← hg]
          split <;> simp
        have hg2 : (if l ∣ n then w.σ ((R i).coeff (n / l)) else 0) = w.world.c g := by
          rw [← w.world.fix g, ← hg]
          change _ = w.σ _
          split <;> simp
        rw [hg1, hg2, hf, one_pow, mul_one, hz, hd] at h
        refine affine_constant (l := l) w ((R i).coeff n) (a i.2 ^ n / lc)
          ((g * b i.2 ^ (n / l) + f - mc' * g ^ l) / lc)
          (div_ne_zero (pow_ne_zero _ (ha _)) lc0) ?_
        have lcn : w.world.c lc ≠ 0 := (map_ne_zero w.world.c).mpr lc0
        apply mul_left_cancel₀ lcn
        simp only [map_div₀, map_sub, map_add, map_mul, map_pow] at h ⊢
        field_simp
        linear_combination -h
  have lift : ∀ i, ∃ P : 𝕜[X], P.map w.world.c = R i := by
    intro i
    refine (mem_lifts _).mp ((lifts_iff_coeff_lifts _).mpr fun n => ?_)
    obtain ⟨c, hc⟩ := all r i (Nat.le_add_left _ _) n
    exact ⟨c, hc.symm⟩
  choose P hP using lift
  -- the first component is nonzero at the site of i0
  have rpos : 0 < r := lt_of_le_of_lt (Nat.zero_le _) i0.2.isLt
  have first0 : R (i0.1, ⟨0, rpos⟩) ≠ 0 := by
    intro h0
    have : ∀ k, ∀ hk : k < r, R (i0.1, ⟨k, hk⟩) = 0 := by
      intro k
      induction k with
      | zero => intro _; exact h0
      | succ k ih =>
        intro hk
        have hk' : k < r := by omega
        have hx := axis (i0.1, ⟨k, hk'⟩)
        rw [ih hk', Polynomial.map_zero, zero_comp, zero_add, comp_zero] at hx
        have h1 : nextComp (fun _ => (1 : O 𝕜)) cpar R (i0.1, ⟨k, hk'⟩) = R (i0.1, ⟨k + 1, hk⟩) := by
          rw [nextComp_eq, Finset.sum_eq_single (i0.1, ⟨k + 1, hk⟩)]
          · rw [C_1, one_mul, comp_X]
          · intro j hj hne
            have := cpar_some (Finset.mem_filter.mp hj).2
            have e : j = (i0.1, ⟨k + 1, hk⟩) := Prod.ext this.1.symm (Fin.ext this.2)
            exact absurd e hne
          · intro h
            exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [cpar]⟩) h
        rw [← h1, hx]
        simp [block, hp.out.ne_zero]
    exact mon.ne_zero (this i0.2.val i0.2.isLt)
  -- the value
  have val := relation_value (l := l) (inc 𝕜) w.σ w.a.τ (fun z => (w.comm z).symm)
    _ _ (fun _ => 1) cpar R add lam mu axis (fun i => ps 𝕜 (Y i)) (cfree w m) sol s hs
  have psum : ∑ i, (R i).eval (cfree w m i) =
      ∑ k : M, (P (k, ⟨0, rpos⟩)).eval₂ w.world.c (thetaO w (m k)) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_eq_single ⟨0, rpos⟩]
    · rw [← hP, eval_map]
      simp [cfree]
    · intro j _ hj
      have : j.val ≠ 0 := fun h => hj (Fin.ext h)
      rw [cfree, ite_eq_right this, additive_zero (add _)]
    · intro h
      exact absurd (Finset.mem_univ _) h
  rw [psum, hz, hd] at val
  -- s is a rational function of x
  let G : 𝕜[X] := C lc * X + C mc' * X ^ l
  have valG : s = ∑ k : M, (P (k, ⟨0, rpos⟩)).eval₂ w.world.c (thetaO w (m k)) +
      G.eval₂ w.world.c (w.σ s) := by
    simpa [G, eval₂_add, eval₂_mul, eval₂_pow] using val
  have hG : 1 ≤ G.natDegree := by
    have : G.natDegree = l := by
      change (C lc * X + C mc' * X ^ l : 𝕜[X]).natDegree = l
      rw [natDegree_add_eq_right_of_natDegree_lt]
      · exact natDegree_C_mul_X_pow _ _ mc0
      · rw [natDegree_C_mul_X_pow _ _ mc0]
        exact lt_of_le_of_lt (natDegree_C_mul_le _ _) (natDegree_X_le.trans_lt hp.out.one_lt)
    omega
  have rep : II174.Laurent.represented w 1 Nat.one_pos s := by
    refine ⟨∑ i, (P i).eval₂ PowerSeries.C (Y i), 1, one_ne_zero, ?_⟩
    rw [map_one, map_one, div_one]
    change inc 𝕜 s = ps 𝕜 _
    rw [← hs, PowerSeries.expand_one, AlgHom.id_apply, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hP, eval₂_map, hom_eval₂]
    congr 1
    ext c
    exact (w.world.atC c).symm
  have mem : (letI := (rho w 1 Nat.one_pos).toAlgebra
      s ∈ IntermediateField.adjoin (RatFunc 𝕜) ({w.σ s} : Set (O 𝕜))) := by
    let := (rho w 1 Nat.one_pos).toAlgebra
    suffices H : (∑ k : M, (P (k, ⟨0, rpos⟩)).eval₂ w.world.c (thetaO w (m k)) +
        G.eval₂ w.world.c (w.σ s)) ∈
        IntermediateField.adjoin (RatFunc 𝕜) ({w.σ s} : Set (O 𝕜)) by rwa [← valG] at H
    refine add_mem (sum_mem fun k _ => ?_) ?_
    · have : (P (k, ⟨0, rpos⟩)).eval₂ w.world.c (thetaO w (m k)) =
          rho w 1 Nat.one_pos ((P (k, ⟨0, rpos⟩)).eval₂ RatFunc.C (thetaRat 𝕜 (m k))) := by
        rw [hom_eval₂]
        congr 1
        ext c
        exact (rho_C w 1 Nat.one_pos c).symm
      rw [this]
      exact IntermediateField.algebraMap_mem _ _
    · have sm := IntermediateField.mem_adjoin_simple_self (RatFunc 𝕜) (w.σ s)
      have cm : ∀ c, w.world.c c ∈ IntermediateField.adjoin (RatFunc 𝕜) ({w.σ s} : Set (O 𝕜)) := by
        intro c
        rw [← rho_C w 1 Nat.one_pos]
        exact IntermediateField.algebraMap_mem _ _
      simp only [G, eval₂_add, eval₂_mul, eval₂_C, eval₂_X, eval₂_pow]
      exact add_mem (mul_mem (cm _) sm) (mul_mem (cm _) (pow_mem sm _))
  obtain ⟨Z, hZ⟩ := (lemma22 w unitq 1 Nat.one_pos).2 s mem rep
  refine no_rational_solution (fun c hc => unit_torsion (l := l) c hc) w.a.pos unitq m minj
    mq mc (fun k => P (k, ⟨0, rpos⟩)) ?_ ⟨i0.1, ?_⟩ G hG Z ?_
  · intro k hk
    have hR : R (k, ⟨0, rpos⟩) ≠ 0 := by
      rw [← hP]
      exact (Polynomial.map_ne_zero_iff w.world.c.injective).mpr hk
    by_contra hdeg
    obtain ⟨c, hc⟩ := natDegree_eq_zero.mp (Nat.lt_one_iff.mp (not_le.mp hdeg))
    apply hR
    have h0 := additive_zero (add (k, ⟨0, rpos⟩))
    rw [← hP, ← hc, Polynomial.map_C, eval_C] at h0
    rw [← hP, ← hc, Polynomial.map_C, h0, C_0]
  · intro h
    apply first0
    rw [← hP, h, Polynomial.map_zero]
  · apply (rho w 1 Nat.one_pos).injective
    rw [map_add, map_sum, hZ]
    conv_lhs => rw [valG]
    have hc : (rho w 1 Nat.one_pos).comp RatFunc.C = w.world.c := RingHom.ext (rho_C w 1 Nat.one_pos)
    congr 1
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [hom_eval₂, hc]
      rfl
    · rw [hom_eval₂, hc, ← rho_sig, hZ]

end CandidateII.Mixed
