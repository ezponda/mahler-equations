import ArticleOne.BUniform
noncomputable section
namespace I6B.Elim
open ArticleI Polynomial
variable {S : Alphabet} {h d M b D : ℕ} {I : Type} [Fintype I]

def startSize (S : Alphabet) (q : ℕ) := prodBase S + q + prodBase S*q

def stepPoly (p : Polynomial ℕ) :=
  let L := p*(2*p)
  let d := 2*(2*p)*L^2*p^3
  let f := 2*p*d
  p+L+d+f+f*p+(p+p*p+(p+2*p))

def singlePoly (p : Polynomial ℕ) := (p+p+p*p+(p+p+1))*p

def pricePoly : ℕ → Polynomial ℕ → Polynomial ℕ
  | 0, p => singlePoly p
  | s+1, p =>
    let t := stepPoly p
    singlePoly p + (t+(p+t)+1) + singlePoly t + pricePoly s t + 1

def contactPoly (S : Alphabet) :=
  pricePoly S.card (C (prodBase S) + X + C (prodBase S)*X)

theorem step_eval (q : ℕ) (p : Polynomial ℕ) :
    (stepPoly p).eval q = nextSize (p.eval q) := by
  simp [stepPoly,nextSize,factorCap,degreeCap,lengthCap]

theorem price_eval (s q : ℕ) (p : Polynomial ℕ) :
    (pricePoly s p).eval q = price s (p.eval q) := by
  induction s generalizing p with
  | zero => simp [pricePoly,price,singlePoly,singleExp]
  | succ s ih =>
    simp only [pricePoly,eval_add,eval_one,ih,step_eval,price,overhead]
    simp [singlePoly,singleExp,step_eval]

theorem contact_eval (q : ℕ) :
    (contactPoly S).eval q = price S.card (startSize S q) := by
  simp [contactPoly,price_eval,startSize]

theorem uniform (hs : Bases S) (hm : 0 < M) (hb : 0 < b)
    (a : I → Weight S M b D) (hi : Independent fun i => (a i).seq)
    (P : Poly I) (sh : Short h P) (nz : P ≠ 0) (deg : P.totalDegree ≤ d) :
    1 + (MvPolynomial.eval (series a) P).order ≤
      (↑((h+1)*2^((contactPoly S).eval (Fintype.card I+d+b*(D+1)+Nat.log 2 (2*M)))) : ℕ∞) := by
  let q := Fintype.card I+d+b*(D+1)+Nat.log 2 (2*M)
  let x := startSize S q
  obtain ⟨L,_,hl,dv,norm,_,ub⟩ := normalize hs hm
  let a' := fun i => (a i).refineMod hl
  have E : (fun i => (a' i).seq) = fun i => (a i).seq := funext fun i => (a i).refine_seq hl dv
  have hi' : Independent fun i => (a' i).seq := by rw [E]; exact hi
  have ee : series a' = series a := by
    funext i; exact congrArg PowerSeries.mk (congrFun E i)
  have xq : q ≤ x := by unfold x startSize; omega
  have gp : 0 < prodBase S := Finset.prod_pos fun i _ => lt_trans Nat.zero_lt_one (hs.gt i)
  have gx (g : S) : g.val ≤ x := by
    have := Nat.le_of_dvd gp (Finset.dvd_prod_of_mem (fun i : S => i.val) (Finset.mem_univ g))
    unfold x startSize
    omega
  have log : Nat.log 2 M + 1 ≤ q := by
    have A := Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 hm.ne')
    rw [← pow_succ'] at A
    have := Nat.le_log_of_pow_le (by decide : 1 < 2) A
    unfold q; omega
  have ml : M ≤ 2^q := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) M).le.trans
    (Nat.pow_le_pow_right (by decide) log)
  have mx : L ≤ 2^x := ub.trans ((bin_mul ml
    (bin_pow (binary (prodBase S)) (show Nat.log 2 M ≤ q by omega))).trans
      (Nat.pow_le_pow_right (by decide) (by unfold x startSize; omega)))
  rw [contact_eval,add_comm,← ee]
  apply uniform_normal S.card le_rfl hs norm hl hb a' hi' P sh nz deg gx _ _ mx
  all_goals unfold q at xq; omega

theorem contact13B (hs : Bases S) (hm : 0 < M) (hb : 0 < b)
    (a : I → Weight S M b D) (hi : Independent fun i => (a i).seq)
    (U : MvPolynomial I (Polynomial K)) (nz : U ≠ 0)
    (height : ∀ m, (U.coeff m).natDegree ≤ h) (deg : U.totalDegree ≤ d) :
    1 + (MvPolynomial.eval (series a) (MvPolynomial.map includeZ U)).order ≤
      (↑((h+1)*2^((contactPoly S).eval (Fintype.card I+d+b*(D+1)+Nat.log 2 (2*M)))) : ℕ∞) := by
  apply uniform hs hm hb a hi _ _ ((MvPolynomial.map_injective includeZ (Polynomial.coe_injective K)).ne nz
    |>.trans_eq (map_zero _))
  · apply Finset.sup_le
    intro m mem
    apply le_trans _ deg
    apply MvPolynomial.le_totalDegree (s := m)
    apply MvPolynomial.mem_support_iff.mpr
    intro z
    apply MvPolynomial.mem_support_iff.mp mem
    rw [MvPolynomial.coeff_map,z,map_zero]
  intro m n hn
  rw [MvPolynomial.coeff_map]
  change PowerSeries.coeff n ((U.coeff m : Polynomial K) : PowerSeries K) = _
  rw [Polynomial.coeff_coe]
  exact Polynomial.coeff_eq_zero_of_natDegree_lt ((height m).trans_lt hn)
end I6B.Elim
