import Core.Program159
import Core.Desc123
namespace II159
open II122 MvPolynomial WittVector
variable {K A I : Type} [Field K] [CommRing A] {l : ℕ} [hp : Fact l.Prime]
    {f : MvPolynomial I K →+* A} {d e : ℕ} {x y : A}

theorem bmul (hx : bounded f d x) (hy : bounded f e y) : bounded f (d+e) (x*y) := by
  obtain ⟨P,rfl,hP⟩ := hx
  obtain ⟨Q,rfl,hQ⟩ := hy
  exact ⟨P*Q,map_mul f P Q,(totalDegree_mul ..).trans (Nat.add_le_add hP hQ)⟩

theorem badd (hx : bounded f d x) (hy : bounded f d y) : bounded f d (x+y) := by
  obtain ⟨P,rfl,hP⟩ := hx
  obtain ⟨Q,rfl,hQ⟩ := hy
  exact ⟨P+Q,map_add f P Q,(totalDegree_add ..).trans (max_le hP hQ)⟩

theorem bmono (hx : bounded f d x) (h : d ≤ e) : bounded f e x := by
  obtain ⟨P,rfl,hP⟩ := hx
  exact ⟨P,rfl,hP.trans h⟩

theorem bnat (f : MvPolynomial I K →+* A) (n : ℕ) : bounded f 0 (n:A) :=
  ⟨n,map_natCast f n,by rw [← map_natCast (C : K →+* MvPolynomial I K) n,totalDegree_C]⟩

theorem bsum {ι : Type} (s : Finset ι) (g : ι → A) (h : ∀ i ∈ s, bounded f d (g i)) :
    bounded f d (∑ i ∈ s, g i) := by
  unfold bounded at h
  choose! P hP dP using h
  refine ⟨∑ i ∈ s, P i,?_,totalDegree_finsetSum_le dP⟩
  rw [map_sum]; exact Finset.sum_congr rfl hP

theorem bpow (hx : bounded f d x) (k : ℕ) : bounded f (k*d) (x^k) := by
  obtain ⟨P,rfl,hP⟩ := hx
  exact ⟨P^k,map_pow f P k,(totalDegree_pow ..).trans (Nat.mul_le_mul_left k hP)⟩

theorem ghostBound (f : MvPolynomial I K →+* A) (z : WittVector l A) (n : ℕ)
    (h : ∀ i, bounded f 1 (z.coeff i)) : bounded f (l^n) (ghostComponent n z) := by
  rw [ghostComponent_apply,wittPolynomial,MvPolynomial.aeval_sum]
  apply bsum
  intro i _
  simp [MvPolynomial.aeval_monomial]
  refine bmono (bmul (bpow (bnat f l) i) (bpow (h i) (l^(n-i)))) ?_
  simpa using Nat.pow_le_pow_right hp.out.pos (Nat.sub_le n i)

end II159
