import Core.Higher164
noncomputable section
namespace II164
open II105 II106 II108 II150 II151 II153 II155 II156 II161 Finset MvPolynomial
open scoped Classical
variable {K L : Type} [Field K] [CharZero K] [NormedField L]
    {l q m M J v w : ℕ} [hp : Fact l.Prime] [NormedAlgebra ℚ_[l] L]
    {j : K →+* L} {I : Type} {G : I → Type} {N : I → Set (K × K)}
    {t : Data l q I G} {u : Fin m → Index q G N}


open II154 II159 II162
variable {R : Subring K}

open II157 II119

variable {T : Tags N G} {d : Pair l j T J} {C : Type} [Field C] [Algebra (ZMod l) C]
    {s : Columns l j G} {i : Fin s.count}

variable (g : Grid t j u M J) (a : Model t d) (gp : g.par = a.par)
    (r : LocalRows C g.columns.dim) (rep : Represents g a gp r)
    (w : Setup C q) [CharP C l]

def project {A : Type} (x : Fin g.columns.dim → A) (i : Fin g.columns.count) :=
  x (g.columns.index.symm ⟨i,⟨0,(g.layout i).2.1⟩⟩)

def seed {A : Type} (y : Fin g.columns.count → A) (k : Fin g.columns.dim) :=
  y (g.columns.index k).1

def bottom (y : Fin g.columns.count → O C) :=
  project g (act (II155.i C) r (w.world.σ ∘ seed g y)) - project g (act (II155.i C) r 0)

omit [CharZero K] in
theorem project_plus {A : Type} [CommRing A] (x y : Fin g.columns.dim → A) :
    project g (plus g.columns x y) = project g x + project g y := by
  funext i
  unfold project plus
  rw [Equiv.apply_symm_apply]
  simp [WittVector.add_coeff_zero,vec,(g.layout i).2.1]

omit [CharZero K] in
theorem project_eq {A : Type} (x y : Fin g.columns.dim → A) (h : project g x = project g y)
    (k : Fin g.columns.dim) (hk : (g.columns.index k).2.val = 0) : x k = y k := by
  have E := congrFun h (g.columns.index k).1
  have e : (⟨(g.columns.index k).1,⟨0,(g.layout _).2.1⟩⟩ :
      Σ i, Fin (g.columns.len i)) = g.columns.index k :=
    Sigma.ext rfl (heq_of_eq (Fin.ext hk.symm))
  unfold project at E
  rwa [e,Equiv.symm_apply_apply] at E

omit [CharZero K] [CharP C l] [Algebra (ZMod l) C] in
theorem untranslate (x y : Fin g.columns.dim → O C)
    (h : act (II155.i C) r (w.world.σ ∘ y) =
      plus g.columns x (act (II155.i C) r 0)) :
    advance g.columns r w y = x := by
  let s := g.columns
  funext k
  change coords s (vec s (phi w.world (r.sys 0) (w.world.σ ∘ y)) -
    vec s (phi w.world (r.sys 0) 0)) k = x k
  rw [phiAct,phiAct,h,← pack_coeff s (coords s (_ - _)) k,← pack_coeff s x k]
  congr 1
  unfold pack
  rw [truncCoords,Pi.sub_apply,map_sub]
  exact sub_eq_iff_eq_add.mpr (pack_add s x _ _)

variable [CharP (O C) l] [IsAlgClosed C]
include rep in
theorem liftBottom (cop : Nat.Coprime q l) (tests : II106.tests C t)
    (x : Fin g.columns.dim → O C) (y : Fin g.columns.count → O C)
    (h : bottom g r w y = project g x) :
    ∃ z, project g z = y ∧ advance g.columns r w z = x := by
  unfold bottom at h
  rw [sub_eq_iff_eq_add,← project_plus] at h
  obtain ⟨z,hz,eq⟩ := higher g a gp r rep cop tests _ _ (project_eq g _ _ h)
  refine ⟨w.world.σ.symm ∘ z,?_,untranslate g r w x _ ?_⟩
  · funext i
    unfold project
    rw [Function.comp_apply,hz _ (by rw [Equiv.apply_symm_apply])]
    simp [seed]
  · rwa [show w.world.σ ∘ (w.world.σ.symm ∘ z) = z by ext; simp]

include rep in
theorem liftDensity (cop : Nat.Coprime q l) (tests : II106.tests C t)
    (first : II150.dense {y | ∃ n : ℕ, 0 < n ∧ (bottom g r w)^[n] y = 0}) :
    II150.dense (kernels g.columns w.world (r.sys 0)) := by
  apply layers g.columns (fun i => (g.layout i).2.1) (kernels g.columns w.world (r.sys 0))
    ⟨1,by decide,advance_zero g r w⟩ (kernel_add g a gp r rep w)
  intro P van
  apply first P
  rintro y ⟨n,hn,hy⟩
  obtain ⟨z,hz,e⟩ := liftKernel _ _ _ rfl (liftBottom g a gp r rep w cop tests) n y hy
  have H := van z ⟨n,hn,e⟩
  have he : (fun i => (vec g.columns z i).coeff 0) = project g z := by
    funext i
    simp [project,vec,(g.layout i).2.1]
  rwa [he,hz] at H

end II164
