import ArticleOne.I4ContactoPartial
open ArticleI Polynomial
namespace I4Contacto
noncomputable section

def L (b : K) := 1-C b*X
lemma normFactor {D : K[X]} (hd : D ≠ 0) {a : K} (ha : a ≠ 0) (h : D.eval a = 0) :
    ∃ (k : ℕ) (Q : K[X]), D = L a⁻¹ ^ (k+1) * Q ∧ Q.eval a ≠ 0 := by
  obtain ⟨B,e,nd⟩ := D.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hd a
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero ((rootMultiplicity_pos hd).mpr h).ne'
  have u : X-C a = L a⁻¹ * C (-a) := by
    unfold L
    rw [sub_mul,one_mul,mul_right_comm (C a⁻¹),← map_mul, mul_neg,inv_mul_cancel₀ ha,map_neg,map_neg,map_one]
    ring
  refine ⟨k,C (-a)^(k+1)*B,?_,?_⟩
  · rw [e,hk,u,mul_pow,mul_assoc]
  · rw [eval_mul,eval_pow,eval_C]
    exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr ha)) (fun z => nd (dvd_iff_isRoot.mpr z))

lemma degL {b : K} (hb : b ≠ 0) : (L b).natDegree = 1 := by
  rw [L,← natDegree_neg,neg_sub,natDegree_sub_eq_left_of_natDegree_lt]
  · rw [natDegree_C_mul hb,natDegree_X]
  · rw [natDegree_C_mul hb,natDegree_X,natDegree_one]; omega

lemma residual {b : K} (k : ℕ) (Q N : K[X]) (q : Q ≠ 0)
    (n : N.natDegree ≤ (L b^(k+1)*Q).natDegree) (c : K) (R : K[X])
    (e : N-C c*(1-L b^(k+1))*Q = L b * R) :
    R.natDegree ≤ (L b^k*Q).natDegree := by
  have l : L b ≠ 0 := linNZ _
  by_cases z : R = 0
  · simp [z]
  have t : (L b*R).natDegree ≤ (L b^(k+1)*Q).natDegree := by
    rw [← e]
    refine (natDegree_sub_le _ _).trans (max_le n ?_)
    rw [natDegree_mul (pow_ne_zero _ l) q]
    apply natDegree_mul_le.trans
    exact Nat.add_le_add_right ((natDegree_C_mul_le _ _).trans
      ((natDegree_sub_le _ _).trans (max_le (by simp) le_rfl))) _
  rw [natDegree_mul l z,pow_succ',mul_assoc,natDegree_mul l (mul_ne_zero (pow_ne_zero _ l) q)] at t
  omega

lemma peelEq {b : K} (k : ℕ) (Q N : K[X]) (q : Q ≠ 0) (c : K) (R : K[X])
    (e : N-C c*(1-L b^(k+1))*Q = L b * R) :
    emb N / emb (L b^(k+1)*Q) =
      emb (C c) * simpleRat b k + emb R / emb (L b^k*Q) := by
  have l : emb (L b) ≠ 0 := RatFunc.algebraMap_ne_zero (linNZ b)
  have y : emb Q ≠ 0 := RatFunc.algebraMap_ne_zero q
  rw [sub_eq_iff_eq_add.mp e]
  unfold simpleRat
  change _ = _ * (1 / emb (L b ^ (k+1)) - 1) + _
  simp only [map_add,map_mul,map_sub,map_one,map_pow,pow_succ]
  field_simp
  ring

def allowed (ok : ℕ → Prop) := seedSpan fun d a => ok d ∧ a ≠ none

theorem decompose (ok : ℕ → Prop) (N D : K[X]) (h0 : D.eval 0 ≠ 0)
    (n0 : N.eval 0 = 0) (n : N.natDegree ≤ D.natDegree)
    (poles : ∀ a : K, D.eval a = 0 → ∃ M : ℕ, 0 < M ∧ a^M = 1 ∧ ∀ d, d ∣ M → ok d) :
    ∃ S ∈ allowed ok, Represents (emb N / emb D) S := by
  let : IsAlgClosed K := closedK
  have hd : D ≠ 0 := fun h => h0 (by rw [h,eval_zero])
  by_cases z : D.natDegree = 0
  · have nz : N = 0 := by
      have u := eq_C_of_natDegree_eq_zero (show N.natDegree = 0 by omega)
      rw [coeff_zero_eq_eval_zero,n0,map_zero] at u
      exact u
    refine ⟨0,Submodule.zero_mem _,?_⟩
    simpa [nz] using polyRep 0
  obtain ⟨a,ha⟩ := (IsAlgClosed.splits D).exists_eval_eq_zero (by
    rw [degree_eq_natDegree hd]; exact_mod_cast z)
  have an : a ≠ 0 := fun e => h0 (e ▸ ha)
  obtain ⟨M,hm,root,good⟩ := poles a ha
  obtain ⟨k,Q,factor,qa⟩ := normFactor hd an ha
  have q : Q ≠ 0 := fun h => qa (by rw [h,eval_zero])
  let b := a⁻¹
  let c := N.eval a / Q.eval a
  have v : (L b).eval a = 0 := by simp [L,b,an]
  have dvd : L b ∣ N-C c*(1-L b^(k+1))*Q := by
    have d : X-C a ∣ N-C c*(1-L b^(k+1))*Q := by
      rw [dvd_iff_isRoot,IsRoot.def,eval_sub,eval_mul,eval_mul,eval_C,eval_sub,
        eval_one,eval_pow,v,zero_pow (by omega),sub_zero,mul_one,div_mul_cancel₀ _ qa,sub_self]
    exact dvd_trans (show L b ∣ X-C a from ⟨C (-a),by
      unfold L b
      rw [sub_mul,one_mul,mul_right_comm (C a⁻¹),← map_mul,mul_neg,inv_mul_cancel₀ an,
        map_neg,map_neg,map_one]
      ring⟩) d
  obtain ⟨R,e⟩ := dvd
  have r0 := congrArg (eval 0) e
  simp [L,n0] at r0
  have fac : D = L b * (L b^k*Q) := by rw [factor,pow_succ',mul_assoc]
  have nz : L b^k*Q ≠ 0 := mul_ne_zero (pow_ne_zero _ (linNZ b)) q
  have lt : (L b^k*Q).natDegree < D.natDegree := by
    rw [fac,natDegree_mul (show L b ≠ 0 from linNZ b) nz,degL (b := b) (inv_ne_zero an)]
    omega
  have h := congrArg (eval 0) fac
  rw [eval_mul] at h
  have r := residual k Q N q (by rwa [factor] at n) c R e
  obtain ⟨S,mem,rep⟩ := decompose ok R (L b^k*Q)
    (right_ne_zero_of_mul (h ▸ h0)) r0.symm r (by
      intro y hy
      apply poles
      rw [fac,eval_mul,hy,mul_zero])
  have part : simplePart b k ∈ allowed ok := by
    apply Submodule.span_mono _ (simpleDivisor hm b (by simp [b,root]) k)
    rintro _ ⟨d,hD,i,⟨u,t⟩,rfl⟩
    exact ⟨d,hD,i,⟨good d u,t⟩,rfl⟩
  refine ⟨c • simplePart b k + S, (allowed ok).add_mem ((allowed ok).smul_mem _ part) mem,?_⟩
  rw [factor,peelEq k Q N q c R e]
  exact (repScalar c (simpleRep b k)).add rep
termination_by D.natDegree
