import Core.Obs260
import Core.Apps204
noncomputable section
namespace II261
open II106 II256 II259 II260 II105
theorem unscale {E R ι : Type} [Field E] [CommRing R] [Algebra E R]
    (x y : ι → R) (c : ι → E) (hc : ∀ i, c i ≠ 0)
    (e : ∀ i, x i = algebraMap E R (c i) * y i) (h : AlgebraicIndependent E x) :
    AlgebraicIndependent E y := by
  let T (a : ι → E) : MvPolynomial ι E →ₐ[E] MvPolynomial ι E := MvPolynomial.aeval (fun i => MvPolynomial.C (a i) * MvPolynomial.X i)
  have H : (MvPolynomial.aeval x).comp (T (fun i => (c i)⁻¹)) = MvPolynomial.aeval y := by
    ext i : 1
    simp only [T,AlgHom.comp_apply,AlgHom.id_apply,MvPolynomial.aeval_X,map_mul,MvPolynomial.aeval_C,MvPolynomial.algebraMap_eq]
    simp [e,← mul_assoc,← map_mul,hc]
  have L : (T c).comp (T (fun i => (c i)⁻¹)) = AlgHom.id E _ := by
    ext i : 1
    simp only [T,AlgHom.comp_apply,AlgHom.id_apply,MvPolynomial.aeval_X,map_mul,MvPolynomial.aeval_C,MvPolynomial.algebraMap_eq]
    simp [← mul_assoc,← map_mul,hc]
  unfold AlgebraicIndependent
  rw [← H]
  apply Function.Injective.comp h
  intro P Q d
  exact (DFunLike.congr_fun L P).symm.trans ((congrArg (T c) d).trans (DFunLike.congr_fun L Q))

variable {K L : Type} [Field K] [CharZero K] {l q : ℕ} {I J : Type} {G : I → Type}
    (t : Data l q I G) (i : J → I) (a : J → ℕ) (ha : ∀ j, 0 < a j)
    (N : I → Set (K × K)) (F : ∀ b : Block N, G b.1 → Germ K)
abbrev Idx (q : ℕ) (G : I → Type) (N : I → Set (K × K)) (i : J → I) :=
  Index q (fun j => G (i j)) (fun j => N (i j))
def lifted (ha : ∀ j, 0 < a j) (b : Block (fun j => N (i j))) (g : G (i b.1)) :=
  expandParameters (a b.1) (ha b.1).ne' (F ⟨i b.1,b.2⟩ g)
theorem solution (h : ∀ b g, solves t b.1 b.2.val g (F b g)) :
    ∀ b g, solves (dilate t i a ha) b.1 b.2.val g (lifted i a N F ha b g) :=
  fun b g => sol t i a ha b.1 b.2.val g _ (h ⟨i b.1,b.2⟩ g)
def allPivot (α : K) (P : ℕ → Prop) := ∀ b : Block N, ∀ h : ℕ, ∃ d,
  vertex t b.1 b.2.val d ∧ ∀ n : ℕ, 0 < n → P n →
    (weight t b.1 b.2.val d).eval (α^(q^h*n)) ≠ 0
theorem piv (α : K) (P : ℕ → Prop) (p : allPivot t N α P)
    (inc : ∀ j m, 0 < m → Nat.Coprime m q → P (m*a j)) :
    ∀ b, pivot (dilate t i a ha) (fun j => N (i j)) α 0 b := by
  intro b h
  obtain ⟨d,v,w⟩ := p ⟨i b.1,b.2⟩ (0+h)
  refine ⟨d,vert t i a ha b.1 _ _ v,?_⟩
  intro m hm cm
  rw [wt,Polynomial.expand_eq_comp_X_pow,Polynomial.eval_comp,Polynomial.eval_pow,
    Polynomial.eval_X,← pow_mul,mul_assoc]
  exact w _ (Nat.mul_pos hm (ha _)) (inc _ m hm cm)

variable [NormedField L] [hp : Fact l.Prime] [NormedAlgebra ℚ_[l] L]
    {C : Type} [Field C] [IsAlgClosed C] [CharP C l] [Algebra (ZMod l) C]
    [Algebra.IsAlgebraic (ZMod l) C] [Algebra.IsAlgebraic ℚ K] [IsAlgClosed K]
    [IsAlgClosure ℚ_[l] L] [Algebra K ℂ]
def raw (α : K) (z : Idx q G N i) :=
  let (g,m,j,r,s) := z.val.2
  value α (F ⟨i z.val.1.1,z.val.1.2⟩ g) (m*a z.val.1.1) j r s
theorem values [∀ b, Nonempty (G b)] (j : K →+* L) (α : K)
    (hq : 2 ≤ q) (c : Nat.Coprime q l) (test : tests C (dilate t i a ha))
    (nodes : ∀ b, ∀ x ∈ N b, ‖j x.1‖ = 1 ∧ ‖j x.2‖ < 1)
    (hs : ∀ b g, solves t b.1 b.2.val g (F b g))
    (lo : 0 < ‖algebraMap K ℂ α‖) (hi : ‖algebraMap K ℂ α‖ < 1)
    (P : ℕ → Prop) (p : allPivot t N α P)
    (inc : ∀ j m, 0 < m → Nat.Coprime m q → P (m*a j)) :
    AlgebraicIndependent K (raw (q:=q) i a N F α) := by
  let M := fun j => N (i j)
  have H := (II204.main204 (C:=C) (dilate t i a ha) M j α hq c test lo hi
    (fun b => nodes (i b)) _ (solution t i a ha N F hs)).1 (piv t i a ha N α P p inc)
  refine unscale _ _ (fun z : Idx q G N i => (a z.val.1.1 : K)^z.val.2.2.2.1)
    (fun z => pow_ne_zero _ (Nat.cast_ne_zero.mpr (ha _).ne')) ?_ H
  intro z
  simpa only [valAt,raw,lifted,value,obs,pow_zero,one_mul] using
    II260.val (ha z.val.1.1) α (F ⟨i z.val.1.1,z.val.1.2⟩ z.val.2.1)
      z.val.2.2.2.1 z.val.2.2.2.2.1 z.val.2.2.2.2.2 z.val.2.2.1
open II185
def germ (z : Idx q G N i) :=
  let (g,m,j,r,s) := z.val.2
  inc (PowerSeries.map (algebraMap K ℂ)
    (PowerSeries.expand (z.val.2.2.1*a z.val.1.1) (Nat.mul_pos z.property.1 (ha z.val.1.1)).ne'
      (obs (F ⟨i z.val.1.1,z.val.1.2⟩ g) j r s)))
theorem germs (j : K →+* L)
    (hq : 2 ≤ q) (c : Nat.Coprime q l) (test : tests C (dilate t i a ha))
    (nodes : ∀ b, ∀ x ∈ N b, ‖j x.1‖ = 1 ∧ ‖j x.2‖ < 1)
    (hs : ∀ b g, solves t b.1 b.2.val g (F b g)) :
    AlgebraicIndependent base (germ (q:=q) i a ha N F) := by
  have H := II185.cor52204 (dilate t i a ha) j (fun b => N (i b)) _ hq c test
    (fun b => nodes (i b)) (solution t i a ha N F hs)
  refine unscale _ _ (fun z : Idx q G N i => (a z.val.1.1 : base)^z.val.2.2.2.1)
    (fun z => pow_ne_zero _ (Nat.cast_ne_zero.mpr (ha _).ne')) ?_ H
  intro z
  have E := congrArg (fun p => inc (PowerSeries.map (algebraMap K ℂ) p))
    (II260.series (ha z.val.1.1) (F ⟨i z.val.1.1,z.val.1.2⟩ z.val.2.1)
      z.val.2.2.2.1 z.val.2.2.2.2.1 z.val.2.2.2.2.2 z.val.2.2.1 z.property.1)
  simp only [map_mul,map_pow,map_natCast] at E ⊢
  exact E
end II261
