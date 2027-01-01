import Core.Deep222
noncomputable section
namespace II222
open II105 II106 II107 II195 Filter
variable {K : Type} [Field K] [CharZero K] [Algebra K ℂ] [IsAlgClosed K] {q : ℕ}
variable (t : System K q) (a b : Lab q) (one : a.val = 1) (hp : b.val.Prime)
include one hp
theorem sufficient (ha : a ∈ t.S) (hb : b ∈ t.S)
    (extra : ∀ d ∈ t.S, d ≠ a → d ≠ b → ¬ b.val ∣ d.val)
    (test : ∀ x : K, disk x → ∀ k : ℕ, (t.A a).eval x = 0 → (t.A b).eval (x^(b.val^k)) ≠ 0)
    (x : K) (hx : disk x) :
    AlgebraicIndependent K (fun z : Obs q => jets t.f (x^z.1.val) z.2) := by
  have pq : 0 < q := lt_of_lt_of_le (by decide) t.hq
  apply cor64 hp pq {y | disk y} (fun _ h => power h)
    (fun z => (t.A a).eval z) (fun z => (t.A b).eval z) test (jets t.f) x hx
    (rows t x) (transport t x hx) (t.deep x hx)
  · intro h i j ne
    obtain ⟨d,hd,e,l,_⟩ := support _ _ _ _ _ _ _ _ ne
    refine ⟨l,?_⟩
    rw [← e]
    change i.1.val*d.val = _ ∨ _ ∨ _
    by_cases h : d = a
    · left;rw [h,one,mul_one]
    by_cases g : d = b
    · exact Or.inr (Or.inl (by subst d;rfl))
    have p := d.property.1
    have u : d.val ≠ 1 := fun e => h (Subtype.ext (e.trans one.symm))
    exact Or.inr (Or.inr ⟨d.val,by omega,extra d hd h g,rfl⟩)
  · intro h i nz
    have r := diagonal t.S t.A (source t.P) _ i.1 i.2 pq a ha nz
    have e : dest i.1 a = i.1 := Subtype.ext (by simp [dest,one])
    rw [e] at r
    exact r
  · intro h i nz
    exact ⟨(dest i.1 b,i.2),rfl,rfl,diagonal _ _ _ _ _ _ pq _ hb nz⟩

theorem necessary (letters : t.S = {a,b}) (x : K) (hx : disk x) (k : ℕ)
    (ha : (t.A a).eval x = 0) (hb : (t.A b).eval (x^(b.val^k)) = 0) :
    ¬ AlgebraicIndependent K (fun z : Obs q => jets t.f (x^z.1.val) z.2) := by
  apply converse64 hp b.property.2 (fun z => (t.A a).eval z) (fun z => (t.A b).eval z)
    (fun z => source t.P z 0) (jets t.f) x k _ ha hb
  intro i
  have y := power hx _ (pow_pos hp.pos i)
  have e := transport t _ y 0 (a,0)
  have ab : a ≠ b := by intro h; have := hp.one_lt; rw [← h,one] at this;omega
  simp [rows,row,letters,ab,sum_add_row,scalar_row,coordinateValue,coeff,dest,one] at e
  simpa [rowValue,add_assoc] using e
end II222
