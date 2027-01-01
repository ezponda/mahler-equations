import Core.Cycle175
noncomputable section
namespace II176
open II106 II175
variable {k I : Type} [Field k]

def maxOrder (d : kˣ →₀ ℚ) : ℕ := d.support.sup orderOf
def GlobalTest (l q : ℕ) (d : I → kˣ →₀ ℚ) :=
  (∀ i, d i ≠ 0) ∧ (∀ i m j n, valid l q m → valid l q n → (i,m) ≠ (j,n) →
    ∀ r : ℚ, 0 < r → ¬ ∀ y : kˣ, d i (y^m) = r * d j (y^n))
def FiniteTest (l q : ℕ) (d : I → kˣ →₀ ℚ) :=
  (∀ i, d i ≠ 0) ∧ ∀ i j, i ≠ j →
    let a := maxOrder (d i)
    let b := maxOrder (d j)
    let m := b/a.gcd b
    let n := a/a.gcd b
    valid l q m → valid l q n → ∀ r : ℚ, 0 < r →
      ¬ ∀ y : kˣ, d i (y^m) = r * d j (y^n)

private theorem attained (d : kˣ →₀ ℚ) (ne : d ≠ 0) :
    ∃ x : kˣ, d x ≠ 0 ∧ orderOf x = maxOrder d := by
  obtain ⟨x,hx,h⟩ := Finset.exists_max_image d.support orderOf
    (Finsupp.support_nonempty_iff.mpr ne)
  exact ⟨x,Finsupp.mem_support_iff.mp hx,le_antisymm (Finset.le_sup hx) (Finset.sup_le h)⟩

private theorem cmpUpper (tors : ∀ x : kˣ, 0 < orderOf x) (d : kˣ →₀ ℚ)
    (m : ℕ) (hm : 0 < m) (x : kˣ) (ne : d (x^m) ≠ 0) : orderOf x ≤ m*maxOrder d := by
  apply le_trans _ (Nat.mul_le_mul_left m (show orderOf (x^m) ≤ maxOrder d from
    Finset.le_sup (Finsupp.mem_support_iff.mpr ne)))
  exact Nat.le_of_dvd (Nat.mul_pos hm (tors _))
    (orderOf_dvd_of_pow_eq_one (by rw [pow_mul,pow_orderOf_eq_one]))

private theorem cmpAttain (l q : ℕ) [Fact l.Prime] [CharP k l] [IsAlgClosed k]
    (tors : ∀ x : kˣ, 0 < orderOf x) (d : kˣ →₀ ℚ) (ne : d ≠ 0)
    (m : ℕ) (hm : valid l q m) :
    ∃ y : kˣ, d (y^m) ≠ 0 ∧ orderOf y = m*maxOrder d := by
  obtain ⟨x,hx,e⟩ := attained d ne
  have nz : (m:k) ≠ 0 := by
    rw [Ne,CharP.cast_eq_zero_iff k l]
    exact (Fact.out : l.Prime).coprime_iff_not_dvd.mp
      (Nat.Coprime.of_dvd_right (dvd_mul_left l q) hm.2).symm
  obtain ⟨y,h,p⟩ := primitiveLift (IsPrimitiveRoot.orderOf x) (tors x) hm.1 nz
  exact ⟨y,by rw [h]; exact hx,by rw [← e]; exact (IsPrimitiveRoot.orderOf y).unique p⟩

private theorem validFactor {l q u a : ℕ} (h : valid l q (u*a)) : valid l q a :=
  ⟨Nat.pos_of_dvd_of_pos (dvd_mul_left _ _) h.1,Nat.Coprime.of_dvd_left (dvd_mul_left _ _) h.2⟩

theorem compareIff (l q : ℕ) [Fact l.Prime] [CharP k l] [IsAlgClosed k]
    (tors : ∀ x : kˣ, 0 < orderOf x) (d : I → kˣ →₀ ℚ) :
    GlobalTest l q d ↔ FiniteTest l q d := by
  constructor
  · intro h
    refine ⟨h.1,?_⟩
    intro i j ij a b m n hm hn
    exact h.2 i m j n hm hn (fun e => ij (Prod.mk.inj e).1)
  intro h
  have pos (i : I) : 0 < maxOrder (d i) := by
    obtain ⟨x,_,e⟩ := attained (d i) (h.1 i)
    rw [← e]
    exact tors x
  refine ⟨h.1,?_⟩
  intro i m j n hm hn ne r hr eq
  obtain ⟨x,hx,ox⟩ := cmpAttain l q tors (d i) (h.1 i) m hm
  obtain ⟨y,hy,oy⟩ := cmpAttain l q tors (d j) (h.1 j) n hn
  have e : m*maxOrder (d i) = n*maxOrder (d j) := by
    apply le_antisymm
    · rw [← ox]
      rw [eq x] at hx
      exact cmpUpper tors _ n hn.1 x (right_ne_zero_of_mul hx)
    · rw [← oy]
      exact cmpUpper tors _ m hm.1 y (by rw [eq]; exact mul_ne_zero hr.ne' hy)
  have ij : i ≠ j := by
    rintro rfl
    exact ne (by rw [Nat.eq_of_mul_eq_mul_right (pos i) e])
  obtain ⟨u,hu,rfl,rfl⟩ := ratioSites (pos i) (pos j) hm e
  apply h.2 i j ij (validFactor hm) (validFactor hn) r hr
  intro z
  obtain ⟨b,hb⟩ := IsAlgClosed.exists_pow_nat_eq (z:k) hu.1
  let w := Units.mk0 b (by intro h; rw [h,zero_pow hu.1.ne'] at hb; exact z.ne_zero hb.symm)
  have ew : w^u = z := Units.ext (by rw [Units.val_pow_eq_pow_val]; exact hb)
  simpa only [pow_mul w u,ew] using eq w
end II176
