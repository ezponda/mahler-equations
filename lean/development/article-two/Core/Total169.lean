import Core.Point169
noncomputable section
namespace II169
open II105 II106 II108 II150 II151 II153 II155 II156 II161 Finset MvPolynomial
open scoped Classical
variable {K L : Type} [Field K] [CharZero K] [NormedField L]
    {l q m M J v w : ℕ} [hp : Fact l.Prime] [NormedAlgebra ℚ_[l] L]
    {j : K →+* L} {I : Type} {G : I → Type} {N : I → Set (K × K)}
    {t : Data l q I G} {u : Fin m → Index q G N}

open II164 II166 II168 II154 II159 II162
variable {R : Subring K}

open II157 II119

variable {T : Tags N G} {d : Pair l j T J} {C : Type} [Field C] [Algebra (ZMod l) C]
    {s : Columns l j G} {i : Fin s.count}

theorem total [CharP (O C) l] (g : Grid t j u M J) (a : Model t d) (gp : g.par = a.par)
    {w : Setup C q} (f : Frame d w) {I' : Type} (e : I' → Key g)
    (inj : Function.Injective e) (H : AddSubgroup (GW g.columns (O C)))
    (dense : ∀ P : MvPolynomial (Fin g.columns.count) (O C),
      (∀ x ∈ H, eval (first g.columns x) P = 0) → P = 0)
    (P : MvPolynomial I' (O C))
    (h : ∀ k ∈ H, eval₂Hom w.world.inc (blend g a gp f (shifted g w k) ∘ e) P = 0) :
    P = 0 := by
  let B (n) := (f.B n).map (MvPolynomial.C : O C →+* MvPolynomial (Key g) (O C))
  let p := changeV g a gp B MvPolynomial.X
  let Q := eval₂Hom MvPolynomial.C (p ∘ e) P
  have E (x : Key g → II155.E C) : eval₂Hom w.world.inc x Q =
      eval₂Hom w.world.inc (blend g a gp f x ∘ e) P := by
    unfold Q
    rw [map_eval₂Hom]
    have c : (eval₂Hom w.world.inc x).comp MvPolynomial.C = w.world.inc := by ext; simp
    rw [c]
    congr 2
    funext j
    simp [p,changeV,B,blend]
  have z : pullTranslation g.columns w.world.inc (point g.columns w.world) Q = 0 := by
    apply denseChange w.world.inc (subgroupDense g.columns (fun i => (g.layout i).2.1) H dense)
    rintro _ ⟨k,hk,rfl⟩
    rw [pullTranslationEval,E]
    exact h k hk
  apply MvPolynomial.funext
  intro x
  let y := Function.extend e (w.world.inc ∘ x) (0 : Key g → II155.E C)
  let D (n) := (f.D n).map w.world.inc
  obtain ⟨v,hv⟩ := plusOnto g.columns (point g.columns w.world) (changeV g a gp D y)
  have inv (n) : (f.B n).map w.world.inc * D n = 1 := by
    have hh := congrArg w.world.inc.mapMatrix (f.inv n)
    rw [map_mul,map_one] at hh
    exact hh
  have a0 := congrArg (eval v) z
  rw [pullTranslationEval,E,hv,blend,inverse g a gp _ D inv] at a0
  have e0 : y ∘ e = w.world.inc ∘ x := by
    funext b
    exact inj.extend_apply _ _ b
  rw [e0,map_zero] at a0
  apply w.world.inc.injective
  rw [map_zero,map_zero,map_eval,eval_map]
  exact a0
end II169
