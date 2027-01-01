import Exact.BandSupport

/-! The slow subspace is proper. One common elimination identity suffices
even when every displayed quotient of leading forms is polynomial. -/
noncomputable section
namespace ArticleI.Axis
open scoped Classical
variable {T : Alphabet} (s : Axis T) {D : MvPolynomial T K}

def slowIdeal (U : RowRing T) : Ideal (MvPolynomial T K) where
  carrier := {P | ∀ t, s.band t ((P : RowRing T)*U) ∈ polynomialBands}
  zero_mem' := by
    intro t
    simp
  add_mem' := by
    intro P Q hp hq t
    rw [MvPolynomial.coe_add,add_mul,map_add]
    exact polynomialBands.add_mem (hp t) (hq t)
  smul_mem' := by
    intro Q P hp t
    rw [smul_eq_mul,MvPolynomial.coe_mul,mul_assoc,bandProduct]
    apply polynomialBands.sum_mem
    intro b _
    obtain ⟨A,a⟩ := hp (t-s.tag b)
    refine ⟨Polynomial.C (Q.coeff b)*Polynomial.X^(b s.x)*A,?_⟩
    rw [a,Polynomial.coe_mul,Polynomial.coe_mul,Polynomial.coe_C,
      Polynomial.coe_pow,Polynomial.coe_X]

theorem slowObstruction (sec : MvPolynomial.X s.x ∣ 1-D) (h : s.cone D)
    (sl : extremePair s.x s.y D s.u s.v) {U : RowRing T}
    (inv : (D : RowRing T)*U = 1) {G : MvPolynomial T K} (hg : G ∈ s.slowIdeal U)
    (free : ∀ a ∈ G.support, a s.x = 0) : G = 0 := by
  by_contra ng
  obtain ⟨b,hb,low⟩ := Finset.exists_min_image G.support (fun a => (s.tag a).1)
    (MvPolynomial.support_nonempty.mpr ng)
  let F := (G : RowRing T)*U
  have eq : (D : RowRing T)*F = (G : RowRing T) := by
    unfold F
    rw [mul_left_comm,inv,mul_one]
  have z := s.weightConvolution D h F (s.tag b).1 (s.tag b).2
    (s.below sec h eq low) 0
  simp only [eq,Nat.cast_zero,add_zero,Prod.mk.eta,zero_add,Finset.sum_range_one,
    Nat.sub_zero] at z
  have nz : PowerSeries.coeff 0 (s.band (s.tag b) (G : RowRing T)) ≠ 0 := by
    have e := s.extract (G : RowRing T) b
    rw [free b hb,MvPolynomial.coeff_coe] at e
    rw [e];exact MvPolynomial.mem_support_iff.mp hb
  obtain ⟨Q,q⟩ := show s.band (s.tag b) F ∈ polynomialBands from
    (show ∀ t, s.band t F ∈ polynomialBands from hg) _
  rw [q,← Polynomial.coe_mul] at z
  rw [z,Polynomial.coeff_coe] at nz
  have nQ : Q ≠ 0 := fun e => nz (by rw [e,mul_zero,Polynomial.coeff_zero])
  have nd := s.faceConstant D sec
  have pos : 0 < (s.face D 0*Q).natDegree := by
    rw [Polynomial.natDegree_mul nd nQ]
    exact (s.faceDegree h sl).trans_le (Nat.le_add_right _ _)
  have last : PowerSeries.coeff (s.face D 0*Q).natDegree (s.band (s.tag b) (G : RowRing T)) ≠ 0 := by
    rw [z,Polynomial.coeff_coe,Polynomial.coeff_natDegree]
    exact Polynomial.leadingCoeff_ne_zero.mpr (mul_ne_zero nd nQ)
  obtain ⟨a,_,e,v⟩ := s.locate last
  rw [MvPolynomial.coeff_coe] at v
  exact pos.ne (by rw [← e,free a (MvPolynomial.mem_support_iff.mpr v)])

theorem fastWitness {ι : Type} [Fintype ι] {L : Labels}
    (sec : MvPolynomial.X s.x ∣ 1-D) (h : s.cone D)
    (sl : extremePair s.x s.y D s.u s.v) {U : RowRing T}
    (inv : (D : RowRing T)*U = 1) {A : ι → L → MvPolynomial T K}
    (least : ∀ B, (∀ i j, D ∣ B*A i j) → D ∣ B) :
    ∃ i j t, s.band t ((A i j : RowRing T)*U) ∉ polynomialBands := by
  by_contra! slow
  have hd : D ∈ s.slowIdeal U := by
    change ∀ t, s.band t ((D : RowRing T)*U) ∈ polynomialBands
    intro t
    rw [inv,bandOne]
    split
    · exact ⟨1,by simp⟩
    exact polynomialBands.zero_mem
  obtain ⟨G,hg,nz,free⟩ := sectionBezout s.x sec least (s.slowIdeal U) hd (fun i j => slow i j)
  exact nz (s.slowObstruction sec h sl inv hg free)
end ArticleI.Axis
