import ArticleOne.I4ContactoSpace
open ArticleI MvPolynomial Finset Real
open scoped Classical
namespace I4Contacto
noncomputable section
variable {S : Alphabet} {L : Labels} {I : Type} [Fintype I]

lemma topRay (hs : PrimeSet S) (x : S) (D : MvPolynomial S K)
    (sec : X x ∣ 1-D) (bad : ¬ ∀ b ∈ D.support, logWeight hs x (log x.val) b ≤ 0) :
    ∃ (u : Expn S) (r : ℝ), 0 < u x ∧ log x.val < r ∧ logWeight hs x r u = 0 ∧
      u ∈ D.support ∧ ∀ b ∈ D.support, logWeight hs x r b ≤ 0 := by
  push Not at bad
  obtain ⟨b,hb,h⟩ := bad
  have ne : b ≠ 0 := by intro e; simp [e] at h
  let a := fun b : Expn S => log (index S b) / b x
  obtain ⟨u,hu,maxi⟩ := exists_max_image (D.support.erase 0) a ⟨_,mem_erase.mpr ⟨ne,hb⟩⟩
  obtain ⟨nu,m⟩ := mem_erase.mp hu
  have pu := (sectionPositive x sec).2 u m nu
  have pb := (sectionPositive x sec).2 b hb ne
  refine ⟨u,a u,pu,lt_of_lt_of_le ?_ (maxi b (mem_erase.mpr ⟨ne,hb⟩)),?_,m,?_⟩
  · apply (lt_div_iff₀ (by positivity : (0:ℝ)<b x)).mpr
    rw [mul_comm]
    exact sub_pos.mp h
  · change log (index S u) - u x*a u = 0
    unfold a
    rw [mul_div_cancel₀ _ (by positivity : (u x:ℝ) ≠ 0),sub_self]
  intro c hc
  by_cases z : c = 0
  · simp [z]
  have pc := (sectionPositive x sec).2 c hc z
  change log (index S c)-c x*a u ≤ 0
  rw [sub_nonpos,mul_comm]
  exact (div_le_iff₀ (by positivity : (0:ℝ)<c x)).mp (maxi c (mem_erase.mpr ⟨z,hc⟩))

lemma properRows (hs : PrimeSet S) (x : S) (D : MvPolynomial S K)
    (N : I → L → MvPolynomial S K) (sec : X x ∣ 1-D)
    (least : ∀ B, (∀ i j, D ∣ B*N i j) → D ∣ B)
    (u : Expn S) (r : ℝ) (px : 0 < u x) (wu : logWeight hs x r u = 0)
    (mem : u ∈ D.support) (cone : ∀ b ∈ D.support, logWeight hs x r b ≤ 0) :
    slowSpaceRows x (logWeight hs x r) D N ≠ ⊤ := by
  intro top
  let W := logWeight hs x r
  let y : I → I → K := fun i => Pi.single i 1
  obtain ⟨B,s,h⟩ := collectSlow x W D N y (by rw [show W = logWeight hs x r from rfl,top]; simp)
  obtain ⟨F,e⟩ := least B (by
    intro i j
    simpa [Blend,Fintype.linearCombination_apply,y,Pi.single_apply,ite_smul] using h i j)
  have sf : X x ∣ 1-F := by
    have t := dvd_sub s.1 (dvd_mul_of_dvd_left sec F)
    rwa [sub_mul,one_mul,← e,sub_sub_sub_cancel_right] at t
  have d := originMem x D sec
  have f := originMem x F sf
  obtain ⟨_,v,_,p,a⟩ := extreme W x D (support_nonempty.mp ⟨_,d⟩)
  obtain ⟨_,w,_,q,c⟩ := extreme W x F (support_nonempty.mp ⟨_,f⟩)
  have l := productPeak W x D F (logInject hs x r) p q (by
    intro i j hi hj eq
    have := (a i hi).2
    have := (c j hj).2
    omega)
  rw [← e] at l
  have pv := px.trans_le (a u ⟨mem,fun i hi => (cone i hi).trans_eq wu.symm⟩).2
  have t := s.2 _ (mem_support_iff.mpr l) (by
    intro z
    have := DFunLike.congr_fun z x
    simp [Finsupp.add_apply] at this
    omega)
  have m := p.2 _ d
  have n := q.2 _ f
  change W (v+w) < 0 at t
  rw [map_add] at t
  rw [map_zero] at m n
  linarith
