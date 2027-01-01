import Core.Regular183
noncomputable section
namespace II183
open PowerSeries II105 II106 II181
open scoped Classical
variable {K Ω ι : Type} [Field K] [NormedField Ω] [Algebra K Ω]
variable (α : K) (Y : ι → PowerSeries K) (y : ι → Ω)
def Rep (U : PowerSeries K) (u : Ω) :=
  ∃ A : MvPolynomial ι (reg α), A.totalDegree ≤ 1 ∧
    MvPolynomial.eval₂ ((algebraMap K Ω).comp (sp α).toRingHom) y A = u ∧
    MvPolynomial.eval₂ (germ α).toRingHom Y A = U

variable {α Y y} {U T : PowerSeries K} {u v : Ω}
theorem base (i : ι) : Rep α Y y (Y i) (y i) :=
  ⟨MvPolynomial.X i,by simp,by simp,by simp⟩
theorem constant {v' : K} (h : (U,v') ∈ reg α) :
    Rep α Y y U (algebraMap K Ω v') :=
  ⟨MvPolynomial.C ⟨_,h⟩,by simp,by rw [MvPolynomial.eval₂_C];rfl,
    by rw [MvPolynomial.eval₂_C];rfl⟩
theorem zero : Rep α Y y 0 0 := ⟨0,by simp,by simp,by simp⟩
theorem add (h : Rep α Y y U u) (g : Rep α Y y T v) : Rep α Y y (U+T) (u+v) := by
  obtain ⟨P,a,b,c⟩ := h
  obtain ⟨Q,d,e,f⟩ := g
  exact ⟨P+Q,(MvPolynomial.totalDegree_add ..).trans (max_le a d),
    by rw [MvPolynomial.eval₂_add,b,e],by rw [MvPolynomial.eval₂_add,c,f]⟩
theorem scale {c : K} (h : (U,c) ∈ reg α) (g : Rep α Y y T v) :
    Rep α Y y (U*T) (algebraMap K Ω c*v) := by
  obtain ⟨P,a,b,e⟩ := g
  refine ⟨MvPolynomial.C ⟨_,h⟩ * P,(MvPolynomial.totalDegree_mul ..).trans ?_,?_,?_⟩
  · simpa using a
  · rw [MvPolynomial.eval₂_mul,MvPolynomial.eval₂_C,b];rfl
  · rw [MvPolynomial.eval₂_mul,MvPolynomial.eval₂_C,e];rfl
theorem sums {J : Type} (s : Finset J) (f : J → PowerSeries K) (g : J → Ω)
    (h : ∀ i ∈ s, Rep α Y y (f i) (g i)) :
    Rep α Y y (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  induction s using Finset.induction_on with
  | empty => simpa using (zero (α:=α) (Y:=Y) (y:=y))
  | insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact add (h i (by simp)) (ih fun j hj => h j (by simp [hj]))

variable [CharZero K]
theorem product (p : Polynomial K) (j d : ℕ) (hd : d ≠ 0) (n : ℕ) (hn : 0 < n)
    (F : PowerSeries K) (v : ℕ → Ω)
    (h : ∀ i ≤ j, Rep α Y y (expand n hn.ne' (expand d hd (theta^[i] F))) (v i)) :
    Rep α Y y (expand n hn.ne' (theta^[j] (p.toPowerSeries * expand d hd F)))
      (∑ i ∈ Finset.range (j+1), algebraMap K Ω
        ((j.choose i:K) * (d:K)^i * (II107.euler^[j-i] p).eval (α^n)) * v i) := by
  rw [theta_iterate_mul,map_sum]
  apply sums
  intro i hi
  have E (m : ℕ) : theta^[m] p.toPowerSeries = (II107.euler^[m] p).toPowerSeries := by
    induction m with
    | zero => rfl
    | succ m ih => rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih,II181.thetaPoly]
  have hc (z : K) : (C z,z) ∈ reg α := (reg α).algebraMap_mem z
  have u := (reg α).mul_mem ((reg α).mul_mem (hc (j.choose i)) (hc ((d:K)^i)))
    (polyReg (II107.euler^[j-i] p) n hn α)
  rw [theta_iterate_expand,E]
  simp only [map_mul,expand_C]
  convert scale (U:=C (j.choose i:K)*C ((d:K)^i)*expand n hn.ne' (II107.euler^[j-i] p).toPowerSeries)
    (c:=(j.choose i:K)*(d:K)^i*(II107.euler^[j-i] p).eval (α^n)) u
    (h i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))) using 1
  · ring
  · simp only [map_mul]
end II183
