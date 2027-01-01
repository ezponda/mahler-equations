import ArticleOne.I4ContactoFace
open ArticleI MvPolynomial Finset
open scoped Classical
namespace I4Contacto
noncomputable section
variable {S : Alphabet} {L : Labels} {ι : Type} [Fintype ι]

theorem supportBound (x : S) (D B N : MvPolynomial S K) (n : ℕ)
    (low : ∀ b : Expn S, b x < n → (D*B).coeff b = N.coeff b)
    (sec : X x ∣ 1-D) (w : WeightFn S) (cone : ∀ b ∈ D.support, w b ≤ 0)
    (C : ℝ) (start : ∀ a ∈ N.support, w a ≤ C)
    (b : Expn S) (hb : b ∈ B.support) (lt : b x < n) : w b ≤ C := by
  by_cases z : b ∈ N.support
  · exact start b z
  have t : ((1-D)*B).coeff b ≠ 0 := by
    rw [sub_mul,one_mul,show (B-D*B).coeff b = B.coeff b - (D*B).coeff b from rfl,
      low b lt,not_ne_iff.mp (mt mem_support_iff.mpr z),sub_zero]
    exact mem_support_iff.mp hb
  rw [coeff_mul] at t
  obtain ⟨⟨a,c⟩,mem,e⟩ := exists_ne_zero_of_sum_ne_zero t
  have eq : a+c=b := mem_antidiagonal.mp mem
  have d : (1-D).coeff a ≠ 0 := left_ne_zero_of_mul e
  have an : a ≠ 0 := by
    intro h
    apply d
    rw [h,← constantCoeff_eq,map_sub,map_one,(sectionPositive x sec).1,sub_self]
  have ha : a ∈ D.support := by
    rw [show (1-D).coeff a = (1 : MvPolynomial S K).coeff a - D.coeff a from rfl,
      coeff_one,ite_eq_right (Ne.symm an),zero_sub] at d
    exact mem_support_iff.mpr (neg_ne_zero.mp d)
  have ax := (sectionPositive x sec).2 a ha an
  have clt : c x < b x := by rw [← eq,Finsupp.add_apply]; omega
  have r := supportBound x D B N n low sec w cone C start c
    (mem_support_iff.mpr (right_ne_zero_of_mul e)) (clt.trans lt)
  rw [← eq,map_add]
  linarith [cone a ha]
termination_by b x

def deviation (x j : S) (u : Expn S) : WeightFn S where
  toFun b := (u x : ℝ)*b j - (u j : ℝ)*b x
  map_zero' := by simp
  map_add' a b := by simp [Finsupp.add_apply]; ring

lemma rayZero (x j : S) (u : Expn S) (w : WeightFn S)
    (inj : ∀ a b, w a = w b → a x = b x → a = b)
    (wu : w u = 0) (b : Expn S) (z : w b = 0) :
    deviation x j u b = 0 := by
  have t : (u x) • b = (b x) • u := inj _ _ (by simp [map_nsmul,z,wu])
    (by simp [Finsupp.smul_apply,smul_eq_mul,mul_comm])
  have e := DFunLike.congr_fun t j
  simp only [Finsupp.smul_apply,smul_eq_mul] at e
  change (u x : ℝ)*b j - (u j : ℝ)*b x = 0
  rw [sub_eq_zero,mul_comm (u j : ℝ)]
  exact_mod_cast e

lemma finiteUpper {α : Type*} (T : Finset α) (F : α → ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a ∈ T, F a ≤ C := by
  refine ⟨∑ a ∈ T, |F a|,Finset.sum_nonneg (fun _ _ => abs_nonneg _),?_⟩
  intro a ha
  exact (le_abs_self _).trans (single_le_sum (f := fun i => |F i|) (fun _ _ => abs_nonneg _) ha)

set_option maxHeartbeats 650000 in
theorem supportCone (x : S) (U D : MvPolynomial S K) (N : ι → L → MvPolynomial S K)
    (defD : D = 1-X x*U)
    (sec : X x ∣ 1-D) (w : WeightFn S) (cone : ∀ b ∈ D.support, w b ≤ 0)
    (inj : ∀ a b, w a = w b → a x = b x → a = b)
    (u : Expn S) (wu : w u = 0) :
    ∃ A C : ℝ, 0 ≤ A ∧ 0 ≤ C ∧
      ∀ n i j (b : Expn S), b ∈ (packet x U n (N i) j).support →
        w b ≤ C ∧ ∀ y : S, |deviation x y u b| ≤ C - A*w b := by
  have low (n : ℕ) (i : ι) (j : L) (b : Expn S) (lt : b x < n) : (D * packet x U n (N i) j).coeff b = (N i j).coeff b := by rw [defD]; exact lowPacket x n U (N i) j b lt
  obtain ⟨A,pa,upper⟩ := finiteUpper (D.support ×ˢ (univ : Finset S))
    (fun z => |deviation x z.2 u z.1| / (-w z.1))
  have top (b) (h : b ∈ D.support) (y : S) : |deviation x y u b| ≤ A * (-w b) := by
    rcases (cone b h).eq_or_lt with z|lt
    · rw [rayZero x y u w inj wu b z,z]; simp
    · exact (div_le_iff₀ (neg_pos.mpr lt)).mp (upper (b,y) (mem_product.mpr ⟨h,mem_univ _⟩))
  let T := univ.biUnion (fun i => univ.biUnion (fun j => (N i j).support))
  obtain ⟨C,pc,base⟩ := finiteUpper (T ×ˢ (univ : Finset S))
    (fun z => |deviation x z.2 u z.1| + (A+1)*|w z.1|)
  refine ⟨A,C,pa,pc,?_⟩
  intro n i j b hb
  have bt : b x < n := by
    have t := mem_support_iff.mp hb
    rw [packet,cutCoeff] at t
    exact by_contradiction fun e => t (ite_eq_right e)
  have init (a) (ha : a ∈ (N i j).support) (y : S) :
      |deviation x y u a| + (A+1)*|w a| ≤ C :=
    base (a,y) (mem_product.mpr ⟨mem_biUnion.mpr ⟨i,mem_univ _,
      mem_biUnion.mpr ⟨j,mem_univ _,ha⟩⟩,mem_univ _⟩)
  have transfer (v : WeightFn S) (hc : ∀ a ∈ D.support, v a ≤ 0)
      (start : ∀ a ∈ (N i j).support, v a ≤ C) : v b ≤ C :=
    supportBound x D _ _ n (low n i j) sec v hc C start b hb bt
  constructor
  · apply transfer w cone
    intro a ha
    nlinarith [init a ha x,abs_nonneg (deviation x x u a),le_abs_self (w a),abs_nonneg (w a)]
  intro y
  have aux (v : WeightFn S) (e : ∀ a, v a ≤ |deviation x y u a|) :
      v b + A*w b ≤ C := by
    let V : WeightFn S := v + A • w
    apply transfer V
    · intro a ha
      change v a + A*w a ≤ 0
      linarith [e a,top a ha y]
    · intro a ha
      change v a + A*w a ≤ C
      nlinarith [init a ha y,e a,le_abs_self (w a),abs_nonneg (w a)]
  rw [abs_le]
  have p := aux (deviation x y u) (fun _ => le_abs_self _)
  have q := aux (-deviation x y u) (fun _ => neg_le_abs _)
  rw [AddMonoidHom.neg_apply] at q
  constructor <;> linarith
