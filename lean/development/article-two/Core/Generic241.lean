import Core.Common241
noncomputable section
namespace II241
open II105 II106 II107 II108 II150 II151 II153 II154 II155 II156 II157 II159 II232 II236 II237 Finset MvPolynomial
open scoped Classical
variable {K L : Type} [Field K] [CharZero K] [NormedField L]
    {l q J : ℕ} [hp : Fact l.Prime] [NormedAlgebra ℚ_[l] L]
    {j : K →+* L} {I : Type} {G : I → Type} {t : Data l q I G}
    {C S : Type} [Field C] [Algebra (ZMod l) C] [CharP C l]
    [IsAlgClosed C] [Algebra.IsAlgebraic (ZMod l) C] [Fintype S]
open II119
set_option maxHeartbeats 2000000 in
theorem generic (w : Setup C q) (loc : Local21 t w.world) (cop : q.Coprime l)
    (b : S → Σ i, G i) (x k n : S → ℕ) (h : ∀ i, valid l q (x i))
    (inj : Function.Injective (fun i => (b i,x i,k i)))
    (P Q : S → Polynomial (base l j))
    (p : ∀ i, (P i).Monic) (s : ∀ i, (Q i).Monic)
    (p0 : ∀ i, 0 < (P i).natDegree) (q0 : ∀ i, 0 < (Q i).natDegree)
    (unit : ∀ i, IsUnit ((P i).coeff 0))
    (nil : ∀ i, (Q i).map (residue l j) = Polynomial.X^(Q i).natDegree)
    (Z : ∀ i, Rect (P i) (Q i) → PowerSeries (base l j))
    (sz : ∀ i, col j (P i) (Q i) t (b i).1 (b i).2 w.a.pos (Z i)) :
    Function.Injective (eval₂Hom w.world.inc (II232.read (fun z : Σ i, Rect (P i) (Q i) => n z.1)
      (fun z => F j w.world (obs _ (h z.1).1 (k z.1) (Z z.1 z.2))))) := by
  obtain ⟨d,pd,qe⟩ := common P Q b x h p s unit nil (univ.sup k)
  obtain ⟨a,co⟩ := II157.coherent (t:=t) w.a.pos d
  have H := large b x h w loc cop d a co k n (fun i => le_sup (f:=k) (mem_univ i)) inj
  exact II239.joint w.world P Q d.P d.Q p s d.p d.q' pd qe p0 q0 d.p0 d.q0 w.a.pos
    b x k (fun i => (h i).1) (fun i => II159.raw a (b i)) Z (fun i => co (b i)) sz
    n n (fun _ => le_rfl) H
theorem forced {A : Type} [Field A] [CharP A l] (σ : A ≃+* A) (a b d : A)
    (test : ¬ ∃ u v : A, σ u - u = d/a ∧ σ v - a^(l-1)*v = b/a*(u-(σ u)^l)) : d ≠ 0 := by
  intro z
  exact test ⟨0,0,by simp [z,hp.out.ne_zero]⟩
theorem scalar (w : Setup C q) (loc : Local21 t w.world) (cop : q.Coprime l)
    (b : S → Σ i, G i) (x n : S → ℕ) (h : ∀ i, valid l q (x i))
    (inj : Function.Injective (fun i => (b i,x i)))
    (P Q : S → Polynomial (base l j))
    (p : ∀ i, (P i).Monic) (s : ∀ i, (Q i).Monic)
    (p0 : ∀ i, 0 < (P i).natDegree) (q0 : ∀ i, 0 < (Q i).natDegree)
    (unit : ∀ i, IsUnit ((P i).coeff 0))
    (nil : ∀ i, (Q i).map (residue l j) = Polynomial.X^(Q i).natDegree)
    (Z : ∀ i, Rect (P i) (Q i) → PowerSeries (base l j))
    (sz : ∀ i, col j (P i) (Q i) t (b i).1 (b i).2 w.a.pos (Z i)) :
    Function.Injective (eval₂Hom w.world.inc (II232.read (fun z : Σ i, Rect (P i) (Q i) => n z.1)
      (fun z => F j w.world (obs _ (h z.1).1 0 (Z z.1 z.2))))) := by
  apply generic w loc cop b x (fun _ => 0) n h _ P Q p s p0 q0 unit nil Z sz
  intro i r e
  apply inj
  simpa using e
end II241
