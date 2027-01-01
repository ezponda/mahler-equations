import Exact.BandProduct

/-! The denominator cone and the lower support bound of every actual
quotient. The extreme polynomial is nonconstant even after collection. -/
noncomputable section
namespace ArticleI.Axis
open scoped Classical
variable {T : Alphabet} (s : Axis T) {D N : MvPolynomial T K} {U : RowRing T}

def cone (D : MvPolynomial T K) :=
  ∀ b ∈ D.support, 0 ≤ (s.tag b).1 ∧ (s.tag b).2 = 0

theorem inCone (sub : D.vars ⊆ {s.x,s.y}) (sl : extremePair s.x s.y D s.u s.v) :
    s.cone D := by
  intro b hb
  constructor
  · exact sub_nonneg.mpr (by exact_mod_cast sl.2.2.1 b hb)
  funext j
  have z : b j.val = 0 := by
    by_contra v
    have m := sub ((MvPolynomial.mem_vars_iff_mem_support _).mpr
      ⟨b,hb,Finsupp.mem_support_iff.mpr v⟩)
    simp [j.property.1,j.property.2] at m
  simp [tag,z]

theorem faceDegree (h : s.cone D) (sl : extremePair s.x s.y D s.u s.v) :
    0 < (s.face D 0).natDegree := by
  obtain ⟨a,ha,ay,ax⟩ := sl.2.2.2
  have t : s.tag a = (↑(0:ℕ),0) := by
    apply Prod.ext _ (h a ha).2
    simp [tag,ax,ay,mul_comm]
  have e := s.extract (D : RowRing T) a
  rw [t,← sliceImage,Polynomial.coeff_coe,MvPolynomial.coeff_coe] at e
  exact lt_of_lt_of_le (ax.symm ▸ s.pv : 0 < a s.x)
    (Polynomial.le_natDegree_of_ne_zero (e ▸ MvPolynomial.mem_support_iff.mp ha))

theorem ancestor (sec : MvPolynomial.X s.x ∣ 1-D) (h : s.cone D)
    (eq : (D : RowRing T)*U = (N : RowRing T))
    (a : T →₀ ℕ) (nz : MvPowerSeries.coeff a U ≠ 0) :
    ∃ b ∈ N.support, (s.tag b).1 ≤ (s.tag a).1 ∧ (s.tag b).2 = (s.tag a).2 := by
  by_cases ha : a ∈ N.support
  · exact ⟨a,ha,le_rfl,rfl⟩
  have n : MvPowerSeries.coeff a (((1-D : MvPolynomial T K) : RowRing T)*U) ≠ 0 := by
    change MvPowerSeries.coeff a (MvPolynomial.coeToMvPowerSeries.ringHom (1-D)*U) ≠ 0
    rw [map_sub,map_one,MvPolynomial.coeToMvPowerSeries.ringHom_apply,sub_mul,one_mul,eq,map_sub,
      MvPolynomial.coeff_coe,not_ne_iff.mp (mt MvPolynomial.mem_support_iff.mpr ha),sub_zero]
    exact nz
  rw [MvPowerSeries.coeff_mul] at n
  obtain ⟨⟨b,c⟩,m,v⟩ := Finset.exists_ne_zero_of_sum_ne_zero n
  have e : b+c = a := Finset.mem_antidiagonal.mp m
  have d : (1-D).coeff b ≠ 0 := by
    rw [← MvPolynomial.coeff_coe]
    exact left_ne_zero_of_mul v
  have bn : b ≠ 0 := by
    intro z
    apply d
    rw [z,← MvPolynomial.constantCoeff_eq,map_sub,map_one,(sectionPositive s.x sec).1,sub_self]
  have bd : b ∈ D.support := by
    rw [MvPolynomial.coeff_sub,MvPolynomial.coeff_one,if_neg (Ne.symm bn),zero_sub] at d
    exact MvPolynomial.mem_support_iff.mpr (neg_ne_zero.mp d)
  have lt : c s.x < a s.x := by
    rw [← e,Finsupp.add_apply]
    exact Nat.lt_add_of_pos_left ((sectionPositive s.x sec).2 b bd bn)
  obtain ⟨r,hr,l,j⟩ := ancestor sec h eq c (right_ne_zero_of_mul v)
  rw [← e,tagAdd,Prod.fst_add,Prod.snd_add,(h b bd).2,zero_add]
  exact ⟨r,hr,l.trans (le_add_of_nonneg_left (h b bd).1),j⟩
termination_by a s.x

theorem below (sec : MvPolynomial.X s.x ∣ 1-D) (h : s.cone D)
    (eq : (D : RowRing T)*U = (N : RowRing T)) {m : ℤ}
    (low : ∀ a ∈ N.support, m ≤ (s.tag a).1)
    (t : s.Tag) (lt : t.1 < m) : s.band t U = 0 := by
  apply PowerSeries.ext
  intro j
  rw [map_zero]
  by_contra n
  obtain ⟨a,rfl,_,v⟩ := s.locate n
  obtain ⟨b,hb,l,_⟩ := s.ancestor sec h eq a v
  exact lt.not_ge ((low b hb).trans l)
end ArticleI.Axis
