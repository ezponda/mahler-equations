import ArticleOne.I4ContactoAngleRound
open Real Finset
open scoped Classical
namespace I4Contacto.Angles
noncomputable section
variable {p q H : ℕ} {ε P L : ℝ}

structure Atlas (p q H : ℕ) (P L : ℝ) where
  s : Finset ℝ
  w : ℝ → Witness p q
  eq : ∀ i ∈ s, ratio (w i) = i
  nz : ∀ i ∈ s, i ≠ 0
  notOne : ∀ i ∈ s, i ≠ 1
  size : ∀ i ∈ s, (w i).b ≤ H^2
  high : ∀ i ∈ s, 2*H^2 < q^(w i).j

def good (p q H : ℕ) (ε : ℝ) (i j : ℕ) :=
  ∃ A B : ℤ, A*(q:ℤ)^j-B*(p:ℤ)^i=1 ∧ admissible H ε (A/(p:ℝ)^i)

theorem build (cop : p.Coprime q) (hp : 1 < p) (hq : 1 < q)
    (pl : 0 < L) (cost : 2*ε*L ≤ exp (-(2*P))) (T : Finset (ℕ × ℕ))
    (bounds : ∀ u ∈ T, H < p^u.1 ∧ 2*H^2 < q^u.2 ∧ 1 ≤ (p:ℝ)^u.1*q^u.2*ε) :
    ∃ a : Atlas p q H P L, ∀ u ∈ T, ¬ good p q H ε u.1 u.2 →
      ∃ r ∈ a.s, ∀ x y, |x-u.1*log p| ≤ P → |y-u.2*log q| ≤ P → region (a.w r) P L x y := by
  let F := T.filter fun u => ¬ good p q H ε u.1 u.2
  have bad (u : ↥F) :
      ∃ w : Witness p q, w.i=u.val.1 ∧ w.j=u.val.2 ∧ w.b ≤ H ∧ w.a ≠ 0 ∧ w.a ≠ w.b ∧
        |(w.a:ℝ)| ≤ 2*(p:ℝ)^w.i*q^w.j*ε*w.b := by
    obtain ⟨m,n⟩ := mem_filter.mp u.property
    obtain ⟨l,h,g⟩ := bounds _ m
    obtain ⟨A,B,e⟩ := bezout cop u.val.1 u.val.2
    have lt : H < q^u.val.2 := by nlinarith
    obtain ⟨w,i,j,b,c,d,k⟩ := failure e l lt g (fun z => n ⟨A,B,e,z⟩)
    exact ⟨w,i,j,b,c,d,by rwa [i,j]⟩
  choose v vi vj small nz one bound using bad
  let s := univ.image (ratio ∘ v)
  let dummy : Witness p q := ⟨0,1,by decide,0,0,by simp,by simp⟩
  have env (r : ℝ) : ∃ z : Witness p q, r ∈ s → ratio z = r ∧ z.b ≤ H^2 ∧
      (∀ i : ↥F, ratio (v i) = r → (v i).i ≤ z.i ∧ (v i).j ≤ z.j) ∧
      ∃ i : ↥F, ratio (v i) = r ∧ (v i).j = z.j := by
    by_cases h : r ∈ s
    · obtain ⟨z,e,c,d,i,_,a,b⟩ := envelope univ v (fun i _ => small i) r h
      exact ⟨z,fun _ => ⟨e,c,fun i => d i (mem_univ _),i,a,b⟩⟩
    exact ⟨dummy,fun m => (h m).elim⟩
  choose w hw using env
  have non (r) (h : r ∈ s) : r ≠ 0 := by
    obtain ⟨i,e,_⟩ := (hw r h).2.2.2
    rw [← e,ratio]
    exact div_ne_zero (by exact_mod_cast nz i) (by exact_mod_cast (v i).pos.ne')
  have noOne (r) (h : r ∈ s) : r ≠ 1 := by
    obtain ⟨i,e,_⟩ := (hw r h).2.2.2
    have pos := (v i).pos
    rw [← e,ratio,Ne,div_eq_iff (by positivity),one_mul]
    exact_mod_cast one i
  have high (r) (h : r ∈ s) : 2*H^2 < q^(w r).j := by
    obtain ⟨i,_,e⟩ := (hw r h).2.2.2
    rw [← e,vj]
    exact (bounds _ (mem_filter.mp i.property).1).2.1
  refine ⟨⟨s,w,fun i hi => (hw i hi).1,non,noOne,fun i hi => (hw i hi).2.1,high⟩,?_⟩
  intro u m n
  let i : ↥F := ⟨u,mem_filter.mpr ⟨m,n⟩⟩
  have h : ratio (v i) ∈ s := mem_image_of_mem (ratio ∘ v) (mem_univ i)
  obtain ⟨e,_,d,_⟩ := hw _ h
  obtain ⟨l,r⟩ := d i rfl
  refine ⟨_,h,fun x y a b => square (by omega) (by omega) pl cost (v i) _ e.symm l r (bound i) ?_ ?_⟩
  · rw [vi]; exact a
  rw [vj]; exact b
