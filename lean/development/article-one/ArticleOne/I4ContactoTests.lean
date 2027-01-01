import ArticleOne.I4ContactoBridge
open ArticleI Polynomial
namespace I4Contacto
noncomputable section
variable {ι τ : Type*} [Fintype ι] [Fintype τ] {p : ℕ}

theorem positiveRows (hp : p.Prime) (A E : ι → K[X]) (P : K[X]) (x : ι → τ → Term p)
    (h : ∑ i, (A i : Series) * ((E i : Series) + ∑ t, (x i t).ps) = (P : Series))
    {s : ℕ} (hs : 0 < s) (ζ : Kˣ) (J : Finset ℕ) (m : ℕ → ℕ)
    (pr : ∀ j ∈ J, Nat.Prime j) (other : p ∉ J)
    (high : ∀ j ∈ J, j^(m j) ∣ orderOf ζ)
    (loss : ∀ j ∈ J, s.factorization j < m j)
    (width : ∀ i, (A i).natDegree < s)
    (support : ∀ i t, (∀ j ∈ J, j^(m j) ∣ (x i t).d*(x i t).a.level) → s ∣ (x i t).d)
    (k : ℕ) : Reg (ζ : K) (∑ i, emb (row k A i) * (emb (E i)+∑ t, (x i t).rat)) := by
  let : IsAlgClosed K := closedK
  have denseReg (a : K) : Reg a (∑ i, emb (A i) * ∑ t, (x i t).rat) := by
    have e := rationalIdentity A E P x h
    simp only [mul_add,Finset.sum_add_distrib] at e
    rw [eq_sub_of_add_eq' e]
    exact (regPoly a P).sub (regSum _ fun i => (regPoly a _).mul (regPoly a _))
  have r := positiveOrders hs ζ J m pr high loss A width k
    (fun i t => (x i t).d) (fun i t => (x i t).a.level)
    (fun i t => (x i t).top) (fun i t => (x i t).bot) (fun i t => denNZ _ _)
    (fun i t => (x i t).g.val) (by
      intro i t j hj
      obtain ⟨n,hn⟩ := (x i t).g.property
      have cp : Nat.Coprime j p := (Nat.coprime_primes (pr j hj) hp).mpr
        (fun e => other (e ▸ hj))
      exact (cp.pow_right n).of_dvd_right (orderOf_dvd_of_pow_eq_one hn))
    (fun i t a => denPole _ _ _ _) support (fun a _ => denseReg a) ζ rfl
  simp only [mul_add,Finset.sum_add_distrib]
  exact (regSum _ fun i => (regPoly _ _).mul (regPoly _ _)).add r

theorem positiveInfinity (A E : ι → K[X]) (P : K[X]) (x : ι → τ → Term p)
    (h : ∑ i, (A i : Series) * ((E i : Series) + ∑ t, (x i t).ps) = (P : Series))
    {D s r : ℕ} (degree : ∀ i, (A i).natDegree ≤ D) (dp : P.natDegree ≤ D)
    (big : 2*D < s) (wide : D < r) (divs : r ∣ s)
    (gap : ∀ i j, (E i).coeff j ≠ 0 → s ≤ 2*j → r ∣ j) (k : ℕ) :
    ∑ i, (A i).coeff k * (E i).coeff s = 0 :=
  infinityRows A E _ P degree dp (fun i => degreeSum _ _ fun t => (x i t).bound)
    (rationalIdentity A E P x h) big wide divs gap k

lemma rotPoly (ξ : Kˣ) (P : K[X]) : rot ξ (emb P) = emb (shift ξ P) := by
  rw [rot,RatFunc.coe_mapRingHom_eq_coe_map,RatFunc.map_apply,emb,
    RatFunc.num_algebraMap,RatFunc.denom_algebraMap,map_one,map_one,div_one]

lemma denomShift (F : RatFunc K) (P : K[X]) :
    F.denom.natDegree ≤ (emb P + F).denom.natDegree := by
  apply natDegree_le_of_dvd _ (RatFunc.denom_ne_zero _)
  have t := RatFunc.denom_add_dvd (emb (-P)) (emb P + F)
  have one : (emb (-P)).denom = 1 := RatFunc.denom_algebraMap _
  rw [one,one_mul] at t
  simpa [emb] using t

theorem zeroRows {m c l : ℕ} (hp : p.Prime) (loss : l+c < m)
    (G : Subgroup Kˣ) [Fintype G] (x : ι → Term p) (e : ∀ i, (x i).g = 1)
    (conduct : ∀ i, (x i).a.level.factorization p ≤ c) (E : K[X])
    (small : ∀ ξ : G, let F := emb E + ∑ i, (x i).rat
                      (rot ξ.val F-F).denom.natDegree < p^l) :
    ∃ U : RatFunc K, (∀ ξ : G, rot ξ.val U = U) ∧ Reg 0 U ∧
      RatFunc.eval (RingHom.id K) 0 U = 0 ∧ U.intDegree ≤ 0 ∧
      ∀ a : Kˣ, p^m ∣ orderOf a → Reg (a : K) (emb E + (∑ i, (x i).rat)-U) := by
  let : IsAlgClosed K := closedK
  obtain ⟨U,inv,reg,z,b,good⟩ := zeroOrders hp loss G (fun i => (x i).d)
    (fun i => (x i).a.level) (fun i => (x i).top) (fun i => (x i).bot)
    (fun i => (x i).pos.ne') (fun i => (x i).a.positive.ne') conduct
    (by
      intro i a h
      have t := denPole (x i).a (x i).g.val a (x i).d h
      simpa [e i] using t)
    (by
      intro ξ
      let F := ∑ i, (x i).rat
      change (rot ξ.val F-F).denom.natDegree < _
      apply lt_of_le_of_lt (denomShift _ (shift ξ.val E - E))
      have t := small ξ
      change (rot ξ.val (emb E + F) - (emb E + F)).denom.natDegree < _ at t
      rw [map_add,rotPoly,add_sub_add_comm,← map_sub] at t
      exact t)
  refine ⟨U,inv,reg,z,b,?_⟩
  intro a ha
  rw [add_sub_assoc]
  exact (regPoly _ _).add (good a ha)

theorem zeroInfinity (x : ι → Term p) (E : K[X]) (ξ : Kˣ) {D s : ℕ}
    (small : let F := emb E + ∑ i, (x i).rat
             (rot ξ F-F).num.natDegree ≤ D)
    (large : D < s) (active : ¬orderOf ξ ∣ s) : E.coeff s = 0 := by
  let F := ∑ i, (x i).rat
  let R := rot ξ (emb E + F) - (emb E + F)
  have deg : R.intDegree ≤ D := by
    change R.num.natDegree ≤ D at small
    rw [RatFunc.intDegree]
    omega
  have b : F.intDegree ≤ 0 := degreeSum _ _ fun i => (x i).bound
  have t : (-(rot ξ F-F)).intDegree ≤ D := by
    rw [RatFunc.intDegree_neg,sub_eq_add_neg]
    apply addDegree
    · rw [rotDeg]; omega
    · rw [RatFunc.intDegree_neg]; omega
  have e : emb (shift ξ E - E) = R + -(rot ξ F-F) := by
    unfold R
    rw [map_add,rotPoly,map_sub]
    ring
  have d := addDegree deg t
  rw [← e,emb,RatFunc.intDegree_polynomial] at d
  have z := coeff_eq_zero_of_natDegree_lt (p := shift ξ E - E) (n := s) (by omega)
  rw [coeff_sub] at z
  change (E.comp (C (ξ : K)*X)).coeff s - E.coeff s = 0 at z
  rw [comp_C_mul_X_coeff,← mul_sub_one] at z
  refine (mul_eq_zero.mp z).resolve_right ?_
  intro u
  apply active
  apply orderOf_dvd_iff_pow_eq_one.mpr
  apply Units.ext
  rw [Units.val_pow_eq_pow_val]
  exact sub_eq_zero.mp u
