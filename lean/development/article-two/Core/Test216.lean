import Core.Periodic216
namespace II216
open II175 II106 Polynomial
variable {K I : Type} [Field K] [IsAlgClosed K] {l q : ℕ} [Fact l.Prime] [CharP K l] {G : I → Type}
theorem periodicTest (t : Data l q I G) (hq : 2 ≤ q) (cop : q.Coprime l) (T : ℕ)
    (an : ∀ i, red K (t.A i) * red K (t.B i) * red K (t.D i) ≠ 0)
    (root : ∀ i, ∃ x : Kˣ, (red K (t.A i)).IsRoot (x:K))
    (all : ∀ i (x : Kˣ), (red K (t.A i)).IsRoot (x:K) → Periodic q x ∧ orderOf x = T)
    (disj : ∀ i j (x : Kˣ), (red K (t.A i)).IsRoot (x:K) → (red K (t.A j)).IsRoot (x:K) → i = j)
    (hh : ∀ i, H2 l q (red K (t.A i)) (red K (t.D i)))
    (hg : ∀ i, H3 K t i) : tests K t := by
  have qn : (q:K) ≠ 0 := by
    rw [Ne,CharP.cast_eq_zero_iff K l]
    exact (Fact.out : l.Prime).coprime_iff_not_dvd.mp cop.symm
  have na (i) := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (an i)).1).1
  have div (i m) (x : Kˣ) : divA t i m x ≠ 0 ↔ (red K (t.A i)).IsRoot ((x^m:Kˣ):K) := by
    rw [Units.val_pow_eq_pow_val,← rootMultiplicity_pos (na i),Nat.pos_iff_ne_zero]
    simp [divA]
  have lift (i m) (hm : valid l q m) : ∃ y : Kˣ, divA t i m y ≠ 0 ∧ orderOf y = m*T := by
    obtain ⟨x,hx⟩ := root i
    obtain ⟨p,e⟩ := all i x hx
    obtain ⟨y,_,hy,ho⟩ := periodicLift hq p hm
    exact ⟨y,(div _ _ _).mpr (by rw [hy];exact hx),by rw [ho,e]⟩
  have top (i m) (hm : valid l q m) (x : Kˣ) (h : divA t i m x ≠ 0) :
      Periodic q x ∧ orderOf x ≤ m*T := by
    obtain ⟨p,e⟩ := all i _ ((div _ _ _).mp h)
    refine ⟨reflect hq (Nat.Coprime.of_dvd_right (dvd_mul_right q l) hm.2).symm p,?_⟩
    rw [← e]
    exact Nat.le_of_dvd (Nat.mul_pos hm.1 (cycleOrder hq p).1)
      (orderOf_dvd_of_pow_eq_one (by rw [pow_mul,pow_orderOf_eq_one]))
  refine ⟨an,?_,?_,fun i => ?_⟩
  · intro i m hm e
    obtain ⟨y,hy,_⟩ := lift i m hm
    exact hy (rigid hq qn (fun x h => (top i m hm x h).1) e y)
  · intro i m j n hm hn neq r hr e
    have eq (x : Kˣ) : divA t i m x = r * divA t j n x := by
      apply sub_eq_zero.mp
      apply rigid hq qn _ e
      intro y h
      by_cases a : divA t i m y = 0
      · exact (top j n hn y (by intro b; simp [a,b] at h)).1
      exact (top i m hm y a).1
    obtain ⟨x,hx,ex⟩ := lift i m hm
    obtain ⟨y,hy,ey⟩ := lift j n hn
    have jx : divA t j n x ≠ 0 := fun h => hx (by rw [eq,h,mul_zero])
    have iy : divA t i m y ≠ 0 := by rw [eq]; exact mul_ne_zero hr.ne' hy
    have tp : 0 < T := by
      obtain ⟨p,e'⟩ := all i _ ((div _ _ _).mp hx)
      rw [← e']
      exact (cycleOrder hq p).1
    have mn : m = n := Nat.eq_of_mul_eq_mul_right tp (le_antisymm (ex ▸ (top j n hn x jx).2) (ey ▸ (top i m hm y iy).2))
    subst n
    exact neq (by rw [disj i j _ ((div _ _ _).mp hx) ((div _ _ _).mp jx)])
  · have n := an i
    simp only [mul_ne_zero_iff] at n
    have d := h2 hq cop _ (red K (t.B i)) _ n.1.1 n.2 (hh i)
    exact ⟨d.1,d.2,h3 t i hq cop n.1.1 n.1.2 (hg i)⟩
end II216
