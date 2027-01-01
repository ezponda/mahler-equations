import ArticleOne.I4ContactoRowTest
open ArticleI MvPolynomial Finset
open scoped Classical
namespace I4Contacto
noncomputable section
variable {S : Alphabet}
abbrev Expn (S : Alphabet) := S →₀ ℕ
abbrev WeightFn (S : Alphabet) := Expn S →+ ℝ
def peak (w : WeightFn S) (P : MvPolynomial S K) (a : Expn S) :=
  a ∈ P.support ∧ ∀ b ∈ P.support, w b ≤ w a

lemma extreme (w : WeightFn S) (x : S) (P : MvPolynomial S K) (h : P ≠ 0) :
    ∃ a b, peak w P a ∧ peak w P b ∧ ∀ c, peak w P c → a x ≤ c x ∧ c x ≤ b x := by
  obtain ⟨z,hz,max⟩ := exists_max_image P.support w (MvPolynomial.support_nonempty.mpr h)
  let T := P.support.filter (fun c => w c = w z)
  have he : T.Nonempty := ⟨z,mem_filter.mpr ⟨hz,rfl⟩⟩
  obtain ⟨a,ha,lo⟩ := exists_min_image T (fun c => c x) he
  obtain ⟨b,hb,hi⟩ := exists_max_image T (fun c => c x) he
  have p (c) (hc : c ∈ T) : peak w P c := by
    obtain ⟨m,e⟩ := mem_filter.mp hc
    exact ⟨m,fun u hu => (max u hu).trans_eq e.symm⟩
  refine ⟨a,b,p a ha,p b hb,?_⟩
  intro c hc
  have t : c ∈ T := mem_filter.mpr ⟨hc.1,le_antisymm (max _ hc.1) (hc.2 _ hz)⟩
  exact ⟨lo c t,hi c t⟩

lemma productPeak (w : WeightFn S) (x : S) (D B : MvPolynomial S K)
    (inject : ∀ a b : Expn S, w a = w b → a x = b x → a = b)
    {a b : Expn S} (ha : peak w D a) (hb : peak w B b)
    (unique : ∀ i j, peak w D i → peak w B j → i x+j x = a x+b x → i x = a x) :
    (D*B).coeff (a+b) ≠ 0 := by
  rw [coeff_mul,sum_eq_single (a,b)]
  · exact mul_ne_zero (mem_support_iff.mp ha.1) (mem_support_iff.mp hb.1)
  · rintro ⟨i,j⟩ hij ne
    have e : i+j = a+b := mem_antidiagonal.mp hij
    change D.coeff i * B.coeff j = 0
    by_contra z
    have u := mem_support_iff.mpr (left_ne_zero_of_mul z)
    have v := mem_support_iff.mpr (right_ne_zero_of_mul z)
    have eq := congrArg w e
    rw [map_add,map_add] at eq
    have t : w i = w a := by linarith [ha.2 _ u,hb.2 _ v]
    have r : w j = w b := by linarith
    have p : peak w D i := ⟨u,fun l hl => (ha.2 l hl).trans_eq t.symm⟩
    have q : peak w B j := ⟨v,fun l hl => (hb.2 l hl).trans_eq r.symm⟩
    have ia := inject i a t (unique i j p q (DFunLike.congr_fun e x))
    subst i
    exact ne (Prod.ext rfl (add_left_cancel e))
  · simp

theorem lastPeak (w : WeightFn S) (x : S) (D B R : MvPolynomial S K)
    (inject : ∀ a b : Expn S, w a = w b → a x = b x → a = b)
    (origin : peak w D 0) {u : Expn S} (ray : peak w D u) (pos : 0 < u x)
    (right : ∀ i, peak w D i → i x ≤ u x)
    (rz : R ≠ 0) (flat : ∀ b ∈ R.support, b x = 0)
    {n : ℕ} (hn : 0 < n) (short : ∀ b ∈ B.support, b x < n)
    (low : ∀ b : Expn S, b x < n → (D*B).coeff b = R.coeff b) :
    ∃ b ∈ B.support, n ≤ u x + b x ∧ b x < n ∧
      ∃ r ∈ R.support, w b = w r := by
  obtain ⟨r,hr,maxR⟩ := exists_max_image R.support w (MvPolynomial.support_nonempty.mpr rz)
  have nz : (D*B).coeff r ≠ 0 := by
    rw [low r (by rw [flat r hr]; exact hn)]
    exact mem_support_iff.mp hr
  rw [coeff_mul] at nz
  obtain ⟨⟨i,j⟩,ij,t⟩ := exists_ne_zero_of_sum_ne_zero nz
  have v : j ∈ B.support := mem_support_iff.mpr (right_ne_zero_of_mul t)
  obtain ⟨a,b,ha,hb,ext⟩ := extreme w x B (MvPolynomial.support_nonempty.mp ⟨j,v⟩)
  have wa : w a = w r := by
    apply le_antisymm
    · have p := productPeak w x D B inject origin ha (by
        intro i j _ q e
        have := (ext j q).1
        rw [Finsupp.zero_apply] at e ⊢
        omega)
      rw [zero_add,low a (short _ ha.1)] at p
      exact maxR _ (mem_support_iff.mpr p)
    · have h : i+j=r := mem_antidiagonal.mp ij
      have wi := origin.2 i (mem_support_iff.mpr (left_ne_zero_of_mul t))
      rw [map_zero] at wi
      rw [← h,map_add]
      linarith [ha.2 _ v]
  refine ⟨b,hb.1,?_,short _ hb.1,r,hr,
    (le_antisymm (ha.2 _ hb.1) (hb.2 _ ha.1)).trans wa⟩
  by_contra! h
  have p := productPeak w x D B inject ray hb (by
    intro i j pi pj e
    have := (ext j pj).2
    have := right i pi
    omega)
  rw [low _ (by rw [Finsupp.add_apply]; exact h)] at p
  have z := flat _ (mem_support_iff.mpr p)
  rw [Finsupp.add_apply] at z
  omega

private lemma coeffAdd (b : Expn S) (A B : MvPolynomial S K) :
    (A+B).coeff b = A.coeff b+B.coeff b := rfl

theorem edgeCoordinate (w : WeightFn S) (x : S) (D B N A C R : MvPolynomial S K)
    (inject : ∀ a b : Expn S, w a = w b → a x = b x → a = b)
    (origin : peak w D 0) {u : Expn S} (ray : peak w D u) (pos : 0 < u x)
    (right : ∀ i, peak w D i → i x ≤ u x)
    (rz : R ≠ 0) (flat : ∀ b ∈ R.support, b x = 0)
    (bezout : A*N+C*D = R) {n : ℕ} (size : u x + degreeOf x C < n)
    (low : ∀ b : Expn S, b x < n → (D*B).coeff b = N.coeff b) :
    ∃ b ∈ B.support, b x < n ∧ n ≤ b x + (u x + degreeOf x A) ∧
      ∃ i ∈ A.support, ∃ r ∈ R.support,
        (u x) • (i+b) = (u x) • r + ((i+b) x) • u := by
  let T := cut x n (A*B+C)
  have short (b) (h : b ∈ T.support) : b x < n := by
    have := mem_support_iff.mp h
    rw [show T = _ from rfl,cutCoeff] at this
    exact by_contradiction fun e => this (ite_eq_right e)
  have eq (b : Expn S) (h : b x < n) : (D*T).coeff b = R.coeff b := by
    rw [lowMul x n D T (A*B+C) (fun a l => by unfold T; rw [cutCoeff,ite_eq_left l]) b h,
      mul_add,mul_left_comm,mul_comm D C,coeffAdd,lowMul x n A _ _ low b h,
      ← coeffAdd,bezout]
  obtain ⟨j,hj,big,lt,r,hr,wt⟩ :=
    lastPeak w x D T R inject origin ray pos right rz flat (by omega) short eq
  have t := mem_support_iff.mp hj
  unfold T at t
  have z : C.coeff j = 0 := by
    by_contra v
    have := monomial_le_degreeOf x (mem_support_iff.mpr v)
    omega
  rw [cutCoeff,ite_eq_left lt,coeffAdd,z,add_zero,coeff_mul] at t
  obtain ⟨⟨i,b⟩,mem,e⟩ := exists_ne_zero_of_sum_ne_zero t
  have ij : i+b=j := mem_antidiagonal.mp mem
  have ia : i ∈ A.support := mem_support_iff.mpr (left_ne_zero_of_mul e)
  have ix := monomial_le_degreeOf x ia
  have jx := DFunLike.congr_fun ij x
  rw [Finsupp.add_apply] at jx
  refine ⟨b,mem_support_iff.mpr (right_ne_zero_of_mul e),by omega,by omega,i,ia,r,hr,?_⟩
  rw [ij]
  apply inject
  · have zero := le_antisymm (origin.2 _ ray.1) (ray.2 _ origin.1)
    rw [map_zero] at zero
    rw [map_add,map_nsmul,map_nsmul,map_nsmul,zero,smul_zero,add_zero,wt]
  · simp [Finsupp.smul_apply,flat _ hr,smul_eq_mul,mul_comm]

def logWeight (hs : PrimeSet S) (x : S) (r : ℝ) : WeightFn S where
  toFun a := Real.log (index S a) - a x * r
  map_zero' := by simp [index]
  map_add' a b := by
    have pos (v : Expn S) : (0 : ℝ) < index S v := by exact_mod_cast indexPos hs v
    rw [indexAdd,Nat.cast_mul,Real.log_mul (pos a).ne' (pos b).ne',Finsupp.add_apply,Nat.cast_add]
    ring

lemma logInject (hs : PrimeSet S) (x : S) (r : ℝ) (a b : Expn S)
    (w : logWeight hs x r a = logWeight hs x r b) (e : a x = b x) : a = b := by
  have pos (v : Expn S) : (0 : ℝ) < index S v := by exact_mod_cast indexPos hs v
  change Real.log (index S a) - a x * r = Real.log (index S b) - b x * r at w
  rw [e,sub_left_inj] at w
  apply indexInj hs
  exact_mod_cast Real.log_injOn_pos (pos a) (pos b) w
