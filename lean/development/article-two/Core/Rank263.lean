import Core.Factor262
noncomputable section
namespace II263
open II105 II106 II256 II261
variable {K L : Type} [Field K] [CharZero K] {l q : ℕ} {I J : Type} {G : I → Type}
    (t : Data l q I G) (i : J → I) (a : J → ℕ) (ha : ∀ j, 0 < a j)
    (N : I → Set (K × K)) (F : ∀ b : Block N, G b.1 → Germ K)
    [NormedField L] [hp : Fact l.Prime] [NormedAlgebra ℚ_[l] L]
    {C : Type} [Field C] [IsAlgClosed C] [CharP C l] [Algebra (ZMod l) C]
    [Algebra.IsAlgebraic (ZMod l) C] [Algebra.IsAlgebraic ℚ K] [IsAlgClosed K]
    [IsAlgClosure ℚ_[l] L] [Algebra K ℂ]
def rawAt (α : K) (H : ℕ) (z : Idx q G N i) :=
  let (g,m,j,r,s) := z.val.2
  II260.value α (F ⟨i z.val.1.1,z.val.1.2⟩ g) (q^H*m*a z.val.1.1) j r s
def factor (z : Idx q G N i) : K := (a z.val.1.1 : K)^z.val.2.2.2.1
theorem scaled (α : K) (H : ℕ) (z : Idx q G N i) :
    valAt (q:=q) (fun b => N (i b)) α (lifted i a N F ha) H z =
      algebraMap K ℂ (factor i a N z) * rawAt i a N F α H z :=
  II260.val (ha z.val.1.1) α (F ⟨i z.val.1.1,z.val.1.2⟩ z.val.2.1)
    z.val.2.2.2.1 z.val.2.2.2.2.1 z.val.2.2.2.2.2 (q^H*z.val.2.2.1)

set_option maxHeartbeats 1500000 in
theorem rank [∀ b, Nonempty (G b)] (j : K →+* L) (α : K)
    (hq : 2 ≤ q) (c : Nat.Coprime q l) (test : tests C (dilate t i a ha))
    (nodes : ∀ b, ∀ x ∈ N b, ‖j x.1‖ = 1 ∧ ‖j x.2‖ < 1)
    (hs : ∀ b g, solves t b.1 b.2.val g (F b g))
    (lo : 0 < ‖algebraMap K ℂ α‖) (hi : ‖algebraMap K ℂ α‖ < 1)
    (m : ℕ) (z : Fin m → Idx q G N i) (level : Fin m → ℕ) :
    let M := fun b => N (i b)
    let T := dilate t i a ha
    let ok := fun H => ∀ r, level r ≤ H ∧ pivot T M α H (z r).val.1
    let V := rawAt (q:=q) i a N F α
    let u := fun r => V (level r) (z r)
    let s := factor (q:=q) i a N
    (∃ H, ok H) ∧ ∀ H, ok H →
      ∃ (d : ℕ) (e : Fin d ↪ Idx q G N i) (b : Fin m → K) (A : Matrix (Fin m) (Fin d) K),
        (∀ r, let R := advance (row T M α) (level r) (z r) (H-level r)
              b r = (s (z r))⁻¹ * R.1 ∧
              (∀ k, A r k = (s (z r))⁻¹ * R.2 (e k) * s (e k)) ∧ ↑R.2.support ⊆ Set.range e) ∧
        AffineFormula A b u (V H ∘ e) ∧ RankFormula A b u := by
  intro M T ok V u s
  obtain ⟨ex,all⟩ := (II204.main204 (C:=C) T M j α hq c test lo hi
    (fun b => nodes (i b)) _ (solution t i a ha N F hs)).2 m z level
  refine ⟨ex,?_⟩
  intro H hh
  obtain ⟨d,e,b,A,blocks,rows,aff,_⟩ := all H hh
  let B := fun r => (s (z r))⁻¹ * b r
  let D : Matrix (Fin m) (Fin d) K := fun r k => (s (z r))⁻¹ * A r k * s (e k)
  have nz (w : Idx q G N i) : s w ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (ha _).ne')
  have af : AffineFormula D B u (V H ∘ e) := by
    intro r
    have E := aff r
    simp only [M,Function.comp_apply,scaled i a ha N F] at E
    have nz' := (map_ne_zero_iff (algebraMap K ℂ) (algebraMap K ℂ).injective).mpr (nz (z r))
    change algebraMap K ℂ (s (z r)) * u r = algebraMap K ℂ (b r) + ∑ k, algebraMap K ℂ (A r k) * (algebraMap K ℂ (s (e k)) * V H (e k)) at E
    apply (mul_left_cancel₀ nz')
    refine E.trans ?_
    simp only [D,B,V,Function.comp_apply,map_mul,map_inv₀,mul_add,Finset.mul_sum,
      ← mul_assoc,mul_inv_cancel₀ nz',one_mul]
  refine ⟨d,e,B,D,?_,af,?_⟩
  · intro r
    exact ⟨congrArg _ (rows r).1,fun k => by dsimp [D]; rw [(rows r).2.1 k],(rows r).2.2⟩
  · exact AffineElimination.affine_elimination (K:=K) (E:=K) D B _ (by
      show AlgebraicIndependent K (V H ∘ e)
      let W := valAt (G:=fun b => G (i b)) (q:=q) M α (lifted i a N F ha)
      have good (k) : pivot T M α H (e k).val.1 := by
        obtain ⟨r,er⟩ := blocks k
        rw [er]; exact (hh r).2
      obtain ⟨w⟩ := II155.setup C hq
      have perm := fun b => nodes (i b)
      have sol := solution t i a ha N F hs
      have ct := II204.cor204 T j M _ hq c test w perm sol
      have build := II108.buildPrinted _ (II108.activeOfTests T j test perm) hq c lo hi sol II109.height ct
      have indep : AlgebraicIndependent K (fun u : II107.Good T M α H => W H u.val) :=
        II106.bridge (fun k (u : II107.Good T M α H) => W k u.val) H q hq
          (fun E _ _ => II113.criterion (II117.short q E)) (build H)
      have ai : AlgebraicIndependent K (W H ∘ e) :=
        indep.comp (fun k => ⟨e k,good k⟩) (fun _ _ he =>
          e.injective (congrArg (fun u : II107.Good T M α H => u.val) he))
      exact unscale _ _ (s ∘ e) (fun k => nz _) (fun k => scaled i a ha N F α H (e k)) ai) af
end II263
