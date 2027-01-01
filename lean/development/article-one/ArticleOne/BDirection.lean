import ArticleOne.BLeading
noncomputable section
namespace I6B.Elim
open ArticleI MvPolynomial
open scoped Classical
variable {A : Type} [CommRing A] [Algebra K A]
variable {a m k r l d h t : ℕ}

theorem box_mono {V : Vars A a m k} {x : A} {l' t' : ℕ}
    (p : x ∈ box V h d l t) (u : l ≤ l') (v : t ≤ t') :
    x ∈ box V h d l' t' := by
  apply Submodule.span_mono _ p
  rintro _ ⟨s,⟨b,c,f,g⟩,rfl⟩
  exact ⟨s,⟨b,c,f.trans u,g.trans v⟩,rfl⟩

def monoVal (x : Fin r → A) (s : Fin r →₀ ℕ) := ∏ j, x j ^ s j

omit [Algebra K A] in
theorem mono_step (x : Fin r → A) (s : Fin r →₀ ℕ) (j : Fin r) :
    monoVal x (s + Finsupp.single j 1) = monoVal x s * x j := by
  simp only [monoVal,Finsupp.add_apply,pow_add,Finset.prod_mul_distrib]
  congr 1
  rw [Finset.prod_eq_single j]
  · simp
  · intro i _ ne; simp [ne]
  simp

theorem mono_box {V : Vars A a m k} {x : Fin r → A} (p : ∀ i, x i ∈ box V 0 0 1 1)
    (s : Fin r →₀ ℕ) :
    monoVal x s ∈ box V 0 0 (Finsupp.degree s) (Finsupp.degree s) := by
  have E : Finsupp.degree s = ∑ i, s i := Finsupp.sum_fintype s (fun _ x => x) (by simp)
  rw [E]
  exact box_prod x Finset.univ (fun i => s i) p

theorem mono_diff {V : Vars A a m k} {x y : Fin r → A} (p : ∀ i, x i ∈ box V 0 0 1 1)
    (q : ∀ i, y i ∈ box V 0 0 1 1) (u : ∀ i, x i - y i ∈ box V 0 0 1 0)
    (s : Fin r →₀ ℕ) :
    monoVal x s - monoVal y s ∈ box V 0 0 (Finsupp.degree s) (Finsupp.degree s-1) := by
  suffices H : ∀ n : ℕ, ∀ b : Fin r →₀ ℕ, Finsupp.degree b = n →
      monoVal x b - monoVal y b ∈ box V 0 0 n (n-1) from H _ s rfl
  intro n
  induction n with
  | zero =>
    intro b hb
    rw [(Finsupp.degree_eq_zero_iff b).mp hb]
    simp [monoVal]
  | succ n ih =>
    intro b hb
    have ne : b ≠ 0 := by intro z; rw [z,map_zero] at hb; omega
    obtain ⟨i,hi⟩ := Finsupp.support_nonempty_iff.mpr ne
    let w := b - Finsupp.single i 1
    have E : w + Finsupp.single i 1 = b := tsub_add_cancel_of_le
      (Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi)))
    rw [← E,map_add,Finsupp.degree_single] at hb
    have h : Finsupp.degree w = n := by omega
    rw [← E,mono_step,mono_step,
      show monoVal x w * x i - monoVal y w * y i =
      monoVal x w * (x i - y i) + (monoVal x w - monoVal y w)*y i by ring]
    apply Submodule.add_mem
    · have z := box_mul (mono_box p w) (u i)
      simpa only [h,add_zero,Nat.add_sub_cancel] using z
    by_cases z : n = 0
    · rw [(Finsupp.degree_eq_zero_iff w).mp (h.trans z)]
      simp [monoVal]
    have z' := box_mul (ih w h) (q i)
    rw [show n-1+1 = n by omega] at z'
    exact z'

variable {R : Type} [CommRing R] [IsDomain R] [Algebra K R]

def top (P : MvPolynomial (Fin r) R) :=
  ∑ s ∈ P.support, monomial s (if Finsupp.degree s = P.totalDegree then P.coeff s else 0)

omit [Algebra K R] [IsDomain R] in
theorem top_nonzero {P : MvPolynomial (Fin r) R} (p : P ≠ 0) : top P ≠ 0 := by
  obtain ⟨s,hs,h⟩ := Finset.exists_mem_eq_sup P.support (support_nonempty.mpr p)
    (fun s => s.sum fun _ e => e)
  change P.totalDegree = Finsupp.degree s at h
  intro z
  have E := congrArg (fun Q : MvPolynomial (Fin r) R => Q.coeff s) z
  change (top P).coeff s = _ at E
  rw [top,coeff_sum] at E
  simp [coeff_monomial,hs,h.symm,mem_support_iff.mp hs] at E

theorem direction (P : Fin k → MvPolynomial (Fin r) R) (i : Fin r) (nz : ∀ j, P j ≠ 0) :
    ∃ v : Fin r → K, v i ≠ 0 ∧ ∀ j, eval (fun t => algebraMap K R (v t)) (top (P j)) ≠ 0 := by
  let Q : MvPolynomial (Fin r) R := X i * ∏ j, top (P j)
  have ne : Q ≠ 0 := mul_ne_zero (X_ne_zero _) (Finset.prod_ne_zero_iff.mpr
    (fun j _ => top_nonzero (nz j)))
  by_contra! h
  apply ne
  apply MvPolynomial.funext_set (fun _ => Set.range (algebraMap K R))
    (fun _ => Set.infinite_range_of_injective (algebraMap K R).injective)
  intro x hx
  choose v hv using fun j => (show ∃ c, algebraMap K R c = x j from hx j (Set.mem_univ _))
  unfold Q
  rw [map_mul,map_prod,eval_X,map_zero]
  by_cases z : v i = 0
  · rw [← hv i,z,map_zero,zero_mul]
  obtain ⟨j,hj⟩ := h v z
  rw [show (fun t => algebraMap K R (v t)) = x from funext hv] at hj
  rw [Finset.prod_eq_zero (Finset.mem_univ j) hj,mul_zero]
end I6B.Elim
