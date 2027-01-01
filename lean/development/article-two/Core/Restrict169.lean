import Core.Top169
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
    (r : LocalRows C g.columns.dim) (rep : Represents g a gp r)
    (w : Setup C q) [CharP C l]

variable {w : Setup C q} (f : Frame d w)
def lin (B : ℕ → Mat d (O C)) (k : Key g) : MvPolynomial (Key g) (O C) :=
  ∑ v, MvPolynomial.C (B (lev g.columns k) (idx g a gp k) v) *
    MvPolynomial.X (move g a gp k v)

omit [CharP C l] [Algebra (ZMod l) C] in
theorem linEval {E : Type} [Field E] (ι : O C →+* E)
    (B : ℕ → Mat d (O C)) (x : Key g → E) (k : Key g) :
    eval₂Hom ι x (lin g a gp B k) = changeV g a gp (fun n => (B n).map ι) x k := by
  simp [lin,changeV]

omit [CharP C l] in
theorem limit {J : Type} (e : J → Key g) (inj : Function.Injective e)
    (P : MvPolynomial (Key g) (O C))
    (h : ∀ x y, (∀ i, mix g a gp f x (e i) = mix g a gp f y (e i)) →
      eval x P = eval y P) :
    ∃ Q : MvPolynomial J (O C), ∀ x : Key g → II155.E C,
      eval₂Hom w.world.inc x P = eval₂Hom w.world.inc (blend g a gp f x ∘ e) Q := by
  let z : Key g → MvPolynomial J (O C) := fun k =>
    if h : ∃ j, e j = k then X h.choose else 0
  have ez (i) : z (e i) = X i := by
    have H : ∃ j, e j = e i := ⟨i,rfl⟩
    rw [show z (e i) = X H.choose from dif_pos H,inj H.choose_spec]
  let Z := bind₁ z
  let Q := bind₁ (fun k => Z (lin g a gp f.D k)) P
  let d (i : J) := lin g a gp f.B (e i)
  have E : P = bind₁ d Q := by
    apply MvPolynomial.funext
    intro x
    change eval x P = eval₂Hom (RingHom.id _) x (bind₁ d Q)
    rw [eval₂Hom_bind₁]
    unfold Q
    rw [eval₂Hom_bind₁]
    let y (k) := eval (fun i => mix g a gp f x (e i)) (z k)
    have H (k) : eval₂Hom (RingHom.id (O C))
        (fun i => eval₂Hom (RingHom.id (O C)) x (d i)) (Z (lin g a gp f.D k)) =
        unmix g a gp f y k := by
      unfold Z
      rw [eval₂Hom_bind₁,linEval]
      simp only [d,linEval]
      rfl
    simp only [H]
    apply h
    intro i
    rw [redo]
    simp [y,ez]
  refine ⟨Q,fun x => ?_⟩
  rw [E,eval₂Hom_bind₁]
  simp only [d,linEval]
  rfl
