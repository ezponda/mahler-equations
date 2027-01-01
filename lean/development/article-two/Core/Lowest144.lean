import Core.Pair143
namespace II144
open Polynomial II131 II140 II143
variable {K : Type} [Field K] [Infinite K] {p : ℕ} [hp : Fact p.Prime] [CharP K p]
    {a b : K} {σ : K ≃+* K} {P Q J : K[X]}
omit [Infinite K] [CharP K p] in
theorem degBlock (a : K) (hb : b ≠ 0) : (block p a b).natDegree = p := by
  have E : (C b * X^p).natDegree = p := by simp [natDegree_mul,hb]
  rw [block,natDegree_add_eq_right_of_natDegree_lt,E]
  rw [E]
  exact (natDegree_C_mul_le ..).trans_lt (by rw [natDegree_X]; exact hp.out.one_lt)
theorem shape (x : Pair σ (block p a b) J P Q) (hb : b ≠ 0) :
    J = block p (J.coeff 1) (J.coeff p) := by
  have e := congrArg natDegree x.e
  rw [natDegree_comp,natDegree_comp,degBlock _ hb,tw,natDegree_map_eq_of_injective σ.injective,mul_comm] at e
  have deg := Nat.eq_of_mul_eq_mul_right (x.left.positive (nonzero x.lp)) e.symm
  ext i
  rw [block,coeff_add,coeff_C_mul_X,coeff_C_mul_X_pow]
  by_cases h : i = 1
  · simp [h,Ne.symm hp.out.ne_one]
  by_cases k : i = p
  · simp [k,hp.out.ne_one]
  simp only [ite_eq_right h,ite_eq_right k,zero_add]
  by_contra hn
  obtain ⟨j,rfl⟩ := II129.powers p J x.target (mem_support_iff.mpr hn)
  have l := le_natDegree_of_ne_zero hn
  rw [deg,← pow_one p] at l
  have jle : j ≤ 1 := (pow_le_pow_iff_right₀ hp.out.one_lt).mp (by simpa using l)
  interval_cases j <;> simp_all
theorem firstTerm (x : Pair σ (block p a b) J P Q) (hb : b ≠ 0)
    {F : K[X]} (f : AdditiveEval F) (e : F.comp (block p a b) = J.comp (tw σ F))
    {i : ℕ} (pos : 0 < i) (low : ∀ j < i, F.coeff j = 0) :
    F.coeff i * a^i = J.coeff 1 * σ (F.coeff i) := by
  rw [shape x hb] at e
  have E := II140.first F 0 σ a b 0 (J.coeff 1) (J.coeff p) f (by simpa [tw] using e) i pos low
  simpa using E
def Test (σ : K ≃+* K) (a : K) :=
  ∀ f : K, f ≠ 0 → ∀ i j : ℕ, σ f/f = a^i/a^j → i = j
theorem one (x : Pair σ (block p a b) J P Q) (hb : b ≠ 0)
    {F : K[X]} (f : AdditiveEval F) (e : F.comp (block p a b) = J.comp (tw σ F)) :
    F.coeff 1 * a^1 = J.coeff 1 * σ (F.coeff 1) := by
  apply firstTerm x hb f e (by decide)
  intro j hj
  rw [show j = 0 by omega,coeff_zero_eq_eval_zero,f.origin]
theorem inject (x : Pair σ (block p a b) J P Q) (ha : a ≠ 0) (hb : b ≠ 0)
    (test : Test σ a) {F : K[X]} (f : AdditiveEval F)
    (e : F.comp (block p a b) = J.comp (tw σ F)) (z : F.coeff 1 = 0) : F = 0 := by
  by_contra hn
  let i := F.support.min' (support_nonempty.mpr hn)
  have hi : i ∈ F.support := Finset.min'_mem _ _
  have nz := mem_support_iff.mp hi
  have pos : 0 < i := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,coeff_zero_eq_eval_zero,f.origin] at nz
    contradiction
  have E := firstTerm x hb f e pos (by
    intro j l
    by_contra h
    exact (not_le_of_gt l) (Finset.min'_le _ _ (mem_support_iff.mpr h)))
  have eq := test _ (div_ne_zero nz x.lp) _ _ (II141.ratio σ ha nz x.lp E (one x hb x.left x.e))
  exact nz (eq ▸ z)
theorem fixed (x : Pair σ (block p a b) J P Q) (ha : a ≠ 0) (hb : b ≠ 0) :
    σ (Q.coeff 1 / P.coeff 1) = Q.coeff 1 / P.coeff 1 := by
  have e := II141.ratio σ ha x.lq x.lp (one x hb x.right x.f) (one x hb x.left x.e)
  rw [div_self (pow_ne_zero _ ha)] at e
  exact (div_eq_one_iff_eq (div_ne_zero x.lq x.lp)).mp e
theorem equal (x : Pair σ (block p a b) J P Q) (ha : a ≠ 0) (hb : b ≠ 0)
    (test : Test σ a) (z : Q.coeff 1 / P.coeff 1 = 1) : Q = P := by
  apply sub_eq_zero.mp
  apply inject x ha hb test (x.right.minus x.left)
  · rw [sub_comp,x.f,x.e,← x.target.rightSub]
    simp [tw]
  · rw [coeff_sub,sub_eq_zero]
    exact (div_eq_one_iff_eq x.lp).mp z
theorem sameDegree (x : Pair σ (block p a b) J P Q) (ha : a ≠ 0) (hb : b ≠ 0)
    (test : Test σ a)
    (torsion : ∀ t : K, t ≠ 0 → σ t = t → ∃ n : ℕ, 0 < n ∧ t^n = 1) :
    Q.natDegree = P.natDegree := by
  obtain ⟨n,hn,h⟩ := torsion _ (div_ne_zero x.lq x.lp) (fixed x ha hb)
  cases n with
  | zero => omega
  | succ n =>
    obtain ⟨T,A,B,y,r,d⟩ := II143.powers p x n
    have e := equal y ha hb test (r.trans h)
    rw [e] at d
    exact ((pow_left_inj₀ (Nat.zero_le _) (Nat.zero_le _) hn.ne').mp
      (Nat.eq_of_mul_eq_mul_left (y.left.positive (nonzero y.lp)) d)).symm
