import Core.Outside251
noncomputable section
namespace II252
open II250 II175 II176 Finset
variable {C : Type} [Field C] {q p m n t l : ℕ} {x : Cˣ}
theorem repeatP (hx : Period q x t) (i : ℕ) : x^(q^(t*i)) = x := by
  induction i with
  | zero => simp
  | succ i ih => rw [Nat.mul_succ,pow_add,pow_mul,ih,hx.2]
theorem perPow (hx : Periodic q x) (m : ℕ) : Periodic q (x^m) := by
  obtain ⟨t,ht⟩ := hx
  exact ⟨t,ht.1,by rw [← pow_mul,mul_comm,pow_mul,ht.2]⟩
theorem notPer (hx : Periodic q x) (z : Cˣ) (hz : z ≠ 1)
    (e : ∃ i : ℕ, z^(q^i) = 1) : ¬ Periodic q (x*z) := by
  rintro ⟨a,ha⟩
  obtain ⟨b,hb⟩ := hx
  obtain ⟨i,hi⟩ := e
  have E := repeatP ha (b*i)
  rw [mul_pow,mul_left_comm a b i,repeatP hb] at E
  have l : i ≤ b*(a*i) := (Nat.le_mul_of_pos_left i ha.1).trans (Nat.le_mul_of_pos_left _ hb.1)
  have f : z^(q^(b*(a*i))) = 1 := by
    obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le l
    rw [hv,pow_add,pow_mul,hi,one_pow]
  rw [f] at E
  exact hz (mul_left_cancel E.symm)
variable [IsAlgClosed C] [hp : Fact l.Prime] [Algebra (ZMod l) C] [Algebra.IsAlgebraic (ZMod l) C]
include hp in
theorem lift (hx : Periodic q x) (hm : 0 < m) : ∃ y : Cˣ, Periodic q y ∧ y^m = x := by
  obtain ⟨t,ht⟩ := hx
  obtain ⟨z,rfl⟩ := rootSurj hm x
  let f (i : ℕ) := z^(q^(t*i))
  let : Finite (Set.range f) := ((finiteOrbit (l:=l) z).subset
    (show Set.range f ⊆ Set.range (fun j : ℕ => z^j) from by
      rintro _ ⟨i,rfl⟩;exact ⟨_,rfl⟩)).to_subtype
  obtain ⟨i,j,h,e⟩ := Finite.exists_ne_map_eq_of_infinite (Set.rangeFactorization f)
  have step (i j : ℕ) (lt : i < j) (eq : f i = f j) :
      ∃ y : Cˣ, Periodic q y ∧ y^m = z^m := by
    refine ⟨f i,⟨t*(j-i),Nat.mul_pos ht.1 (by omega),?_⟩,?_⟩
    · conv_rhs => rw [eq]
      unfold f
      rw [← pow_mul,← pow_add,← Nat.left_distrib,Nat.add_sub_of_le lt.le]
    unfold f
    rw [← pow_mul,mul_comm,pow_mul,repeatP ht]
  rcases h.lt_or_gt with lt|lt
  · exact step i j lt (congrArg Subtype.val e)
  exact step j i lt (congrArg Subtype.val e.symm)
def good (q : ℕ) (A : Polynomial C) :=
  A ≠ 0 ∧ (∃ x : Cˣ, Periodic q x ∧ A.IsRoot (x:C)) ∧
  (Free q A 1 ∨ ∀ y : Cˣ, A.IsRoot (y:C) → Periodic q y)
def div (A : Polynomial C) (v : ℚ) (x : Cˣ) := v * A.rootMultiplicity (x:C)
theorem freeClean {A : Polynomial C} (h : Free q A 1) (v : ℚ) (m : ℕ) :
    clean q ((1:Cˣ)^m) 1 (div A v) := by
  intro i _ z ne e
  have H := h.2.2 z ⟨by simpa using notPer h.1 z ne e,e⟩
  simp [div,Polynomial.rootMultiplicity_eq_zero (show ¬ A.IsRoot (z:C) from H)]
theorem perClean {A : Polynomial C} (h : ∀ y : Cˣ, A.IsRoot (y:C) → Periodic q y)
    (v : ℚ) (hx : Period q x t) (m : ℕ) : clean q (x^m) t (div A v) := by
  intro i _ z ne e
  have np := notPer (perPow (perPow ⟨t,hx⟩ m) (q^i)) z ne e
  unfold div
  rw [Polynomial.rootMultiplicity_eq_zero (mt (h _) np),Nat.cast_zero,mul_zero]
theorem positive {A : Polynomial C} (ha : A ≠ 0) {v : ℚ} (hv : 0 < v)
    (hx : A.IsRoot (x:C)) (ht : 0 < t) : 0 < trace q x t (div A v) 1 := by
  apply sum_pos' (fun i _ => by unfold div; positivity)
  refine ⟨0,mem_range.mpr ht,?_⟩
  simp only [pow_zero,pow_one,mul_one,div]
  exact mul_pos hv (by exact_mod_cast (Polynomial.rootMultiplicity_pos ha).mpr hx)
include hp in
theorem chooseOrbit {A B : Polynomial C} (ha : good q A) (hb : good q B)
    {v w : ℚ} (hv : 0 < v) (hw : 0 < w) (hm : 0 < m)
    (e : II106.cob q (fun y : Cˣ => div A v (y^m) - div B w (y^n))) :
    ∃ (y : Cˣ) (t : ℕ), Period q y t ∧ clean q (y^m) t (div A v) ∧
      clean q (y^n) t (div B w) ∧ trace q (y^m) t (div A v) 1 ≠ 0 := by
  have same : div A v (1:Cˣ) = div B w 1 := by
    obtain ⟨u,h⟩ := e
    simpa [sub_eq_zero] using h 1
  have nz (P : Polynomial C) (hn : P ≠ 0) (r : ℚ) (hr : 0 < r) :
      div P r (1:Cˣ) ≠ 0 ↔ P.IsRoot 1 := by
    simp [div,hr.ne',hn]
  have iff : A.IsRoot 1 ↔ B.IsRoot 1 := by rw [← nz A ha.1 v hv,← nz B hb.1 w hw,same]
  by_cases root : A.IsRoot 1
  · have free (P : Polynomial C) (H : good q P) (r : P.IsRoot 1) : Free q P 1 := by
      rcases H.2.2 with a|a
      · exact a
      exact ⟨⟨1,one_pos,one_pow _⟩,r,fun z hz h => hz.1 (a z h)⟩
    refine ⟨1,1,⟨one_pos,one_pow _⟩,freeClean (free A ha root) v m,
      freeClean (free B hb (iff.mp root)) w n,?_⟩
    simpa [trace] using (nz A ha.1 v hv).mpr root
  obtain ⟨x,hx,r⟩ := ha.2.1
  obtain ⟨y,⟨t,ht⟩,ey⟩ := lift (l:=l) hx hm
  refine ⟨y,t,ht,perClean (ha.2.2.resolve_left (fun H => root H.2.1)) v ht m,
    perClean (hb.2.2.resolve_left (fun H => root (iff.mpr H.2.1))) w ht n,?_⟩
  rw [ey]
  exact (positive ha.1 hv r ht.1).ne'
variable [CharP C l]
include hp in
theorem collision {A B : Polynomial C} (ha : good q A) (hb : good q B)
    {v w : ℚ} (hv : 0 < v) (hw : 0 < w) (hm : 0 < m) (hn : 0 < n)
    (hq : 2 ≤ q) (cop : q.Coprime l) (im : ¬ q ∣ m) (in' : ¬ q ∣ n)
    (e : II106.cob q (fun y : Cˣ => div A v (y^m) - div B w (y^n))) :
    II249.part q m = II249.part q n := by
  obtain ⟨y,t,hy,ca,cb,nz⟩ := chooseOrbit (l:=l) ha hb hv hw hm e
  obtain ⟨u,eq⟩ := e
  let s := trace q y t u 1 / trace q (y^m) t (div A v) 1
  have H (p : ℕ) (h : p ∈ q.primeFactors) :
      (∃ i : ℤ, s = i) ∧ (q.factorization p : ℚ)*s =
        (m.factorization p : ℚ) - (n.factorization p : ℚ) := by
    obtain ⟨hp,dvd,ne⟩ := Nat.mem_primeFactors.mp h
    exact II251.slope hy _ _ ca cb u eq nz hp (cop.of_dvd_left dvd)
      (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp h)) (by omega) hm hn
  obtain ⟨p,hp⟩ := Nat.exists_prime_and_dvd (show q ≠ 1 by omega)
  exact II251.noSlope hq hm hn im in' s (H p (Nat.mem_primeFactors.mpr
    ⟨hp.1,hp.2,by omega⟩)).1 (fun p h => (H p h).2)
end II252
