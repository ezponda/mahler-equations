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

variable (g : Grid t j u M J) (a : Model t d) (gp : g.par = a.par)

omit [Algebra (ZMod l) C] in
private theorem basis {J' : Type} (e : J' → Key g) (inj : Function.Injective e)
    (cl : ∀ i v, ∃ k, e k = move g a gp (e i) v)
    (B D : ℕ → Mat d (O C)) (inv : ∀ n, B n * D n = 1)
    (w : Setup C q) (y : Key g → E C)
    (h : Function.Injective (eval₂Hom w.world.inc (y ∘ e))) :
    Function.Injective (eval₂Hom w.world.inc
      (changeV g a gp (fun n => (B n).map w.world.inc) y ∘ e)) := by
  choose p hp using cl
  let Q (i : J') : MvPolynomial J' (O C) :=
    ∑ v, MvPolynomial.C (B (lev g.columns (e i)) (idx g a gp (e i)) v) * X (p i v)
  let F := eval₂Hom MvPolynomial.C Q
  have E' {A : Type} [CommRing A] (φ : O C →+* A) (z : Key g → A) (R : MvPolynomial J' (O C)) :
      eval₂Hom φ (z ∘ e) (F R) =
      eval₂Hom φ (changeV g a gp (fun n => (B n).map φ) z ∘ e) R := by
    unfold F
    rw [map_eval₂Hom]
    have ec : (eval₂Hom φ (z ∘ e)).comp MvPolynomial.C = φ := by ext; simp
    rw [ec]
    congr 2
    funext i
    simp [Q,changeV,hp]
  intro U V he
  rw [← E',← E'] at he
  have H := h he
  let φ := (MvPolynomial.C : O C →+* MvPolynomial J' (O C))
  let X' := Function.extend e (X : J' → MvPolynomial J' (O C)) (0 : Key g → MvPolynomial J' (O C))
  let z := changeV g a gp (fun n => (D n).map φ) X'
  have ei (n) : (B n).map φ * (D n).map φ = 1 := by
    have hh := congrArg φ.mapMatrix (inv n)
    rw [map_mul,map_one] at hh
    exact hh
  have eq := congrArg (eval₂Hom φ (z ∘ e)) H
  have em : X' ∘ e = X := funext fun i => inj.extend_apply _ _ i
  rw [E',E',show changeV g a gp (fun n => (B n).map φ) z = X' from
    II169.inverse g a gp _ _ ei _,em] at eq
  have ed : eval₂Hom φ (X : J' → MvPolynomial J' (O C)) = RingHom.id _ :=
    MvPolynomial.ringHom_ext (by intro a; simp [φ]) (by intro i; simp)
  rwa [ed] at eq

theorem start (r : LocalRows C g.columns.dim) (rep : Represents g a gp r)
    (w : Setup C q) [CharP C l] [CharP (O C) l] [IsAlgClosed C] [Algebra.IsAlgebraic (ZMod l) C]
    (f : Frame d w) (loc : Local21 t w.world) (cop : Nat.Coprime q l) (co : Coherent w.a.pos a) :
    Function.Injective (eval₂Hom w.world.inc (fun k : {k // II168.level0 g.columns k} =>
      blend g a gp f (point g.columns w.world) k.val.val)) := by
  apply basis g a gp (fun k : {k // II168.level0 g.columns k} => k.val.val)
    (Subtype.val_injective.comp Subtype.val_injective) _ f.B f.D f.inv w (point g.columns w.world)
    (genericLayerZero g a gp r rep w loc cop co)
  intro k v
  exact ⟨⟨⟨_,(order_move g a gp k.val.val v).trans k.val.property⟩,
    (lev_move g a gp k.val.val v).trans k.property⟩,rfl⟩

theorem finish {w : Setup C q} (f : Frame d w)
    (h : Function.Injective (eval₂Hom w.world.inc (fun k : II150.Scalar g.columns =>
      blend g a gp f (point g.columns w.world) k.val))) : scalarGeneric g.columns w.world := by
  have cl (k : Scalar g.columns) (v) : ∃ t : Scalar g.columns,
      t.val = move g a gp k.val v := ⟨⟨_,(order_move g a gp k.val v).trans k.property⟩,rfl⟩
  have H := basis g a gp (fun k : Scalar g.columns => k.val) Subtype.val_injective cl
    f.D f.B f.rev w (blend g a gp f (point g.columns w.world)) h
  have ei (n) : (f.D n).map w.world.inc * (f.B n).map w.world.inc = 1 := by
    have hh := congrArg w.world.inc.mapMatrix (f.rev n)
    rw [map_mul,map_one] at hh
    exact hh
  unfold blend at H
  rw [II169.inverse g a gp _ _ ei] at H
  intro P hp hP
  exact hp (H (hP.trans (map_zero _).symm))

end II169
