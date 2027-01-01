import RaySplit
noncomputable section
namespace ArticleI.Roots
open Finset Polynomial
open scoped Classical

def Common (a b : ℕ) := ∃ r i j : ℕ, 2 ≤ r ∧ 0 < i ∧ 0 < j ∧ a = r^i ∧ b = r^j

theorem flip {a b} : Common a b → Common b a := by
  rintro ⟨r,i,j,h,u,v,e,f⟩
  exact ⟨r,j,i,h,v,u,f,e⟩

theorem common (a b m n : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b) (hm : 0 < m) (hn : 0 < n)
    (eq : a^m = b^n) : Common a b := by
  suffices ∀ k a b m n : ℕ, m+n = k → 2 ≤ a → 2 ≤ b → 0 < m → 0 < n →
      a^m = b^n → Common a b from this _ a b m n rfl ha hb hm hn eq
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    have step (x y u v : ℕ) (s : u+v = k) (hx : 2 ≤ x) (hy : 2 ≤ y)
        (hu : 0 < u) (hv : 0 < v) (e : x^u = y^v) (ge : v ≤ u) : Common x y := by
      have dv : x ∣ y := (Nat.pow_dvd_pow_iff hv.ne').mp
        (e ▸ (pow_dvd_pow x ge) : x^v ∣ y^v)
      obtain ⟨c,rfl⟩ := dv
      by_cases one : c = 1
      · exact ⟨x,1,1,hx,by decide,by decide,by simp,by simp [one]⟩
      have hc : 2 ≤ c := by
        by_cases z : c = 0
        · simp [z] at hy
        omega
      have sub : x^(u-v) = c^v := by
        apply Nat.eq_of_mul_eq_mul_left (show 0 < x^v by positivity)
        rw [← pow_add,Nat.add_sub_of_le ge,← mul_pow,e]
      have pos : 0 < u-v := by
        by_contra! h
        rw [show u-v=0 by omega,pow_zero] at sub
        exact (one_lt_pow₀ (show 1 < c by omega) hv.ne').ne sub
      obtain ⟨r,i,j,hr,hi,hj,ex,ec⟩ := ih (u-v+v) (by omega) x c _ _ rfl hx hc pos hv sub
      exact ⟨r,i,i+j,hr,hi,by omega,ex,by rw [pow_add,← ex,← ec]⟩
    intro x y u v s hx hy hu hv e
    rcases le_total v u with l|l
    · exact step x y u v s hx hy hu hv e l
    exact flip (step y x v u (by omega) hy hx hv hu e.symm l)

def Primitive (q : ℕ) := 2 ≤ q ∧ ∀ r e : ℕ, 2 ≤ r → 0 < e → q = r^e → e = 1

theorem unique {a b m n : ℕ} (ha : Primitive a) (hb : Primitive b)
    (hm : 0 < m) (hn : 0 < n) (eq : a^m = b^n) : a = b := by
  obtain ⟨r,i,j,h,u,v,e,f⟩ := common a b m n ha.1 hb.1 hm hn eq
  rw [e,f,ha.2 _ _ h u e,hb.2 _ _ h v f]

theorem root (q : ℕ) (hq : 2 ≤ q) : ∃ r e : ℕ, Primitive r ∧ 0 < e ∧ q = r^e := by
  induction q using Nat.strong_induction_on with
  | h q ih =>
    by_cases h : Primitive q
    · exact ⟨q,1,h,by decide,by simp⟩
    have no : ¬ ∀ r e : ℕ, 2 ≤ r → 0 < e → q = r^e → e = 1 := fun a => h ⟨hq,a⟩
    push Not at no
    obtain ⟨r,e,hr,he,eq,ne⟩ := no
    have lt : r < q := by
      rw [eq]
      simpa using Nat.pow_lt_pow_right (show 1 < r by omega) (show 1 < e by omega)
    obtain ⟨p,i,hp,hi,ei⟩ := ih r lt hr
    exact ⟨p,i*e,hp,by positivity,by rw [pow_mul,← ei,eq]⟩
end ArticleI.Roots
