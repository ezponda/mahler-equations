import Core.ScalarPoint168
noncomputable section
namespace II168
open II105 II106 II108 II150 II151 II153 II155 II156 II161 Finset MvPolynomial
open scoped Classical
variable {K L : Type} [Field K] [CharZero K] [NormedField L]
    {l q m M J v w : ℕ} [hp : Fact l.Prime] [NormedAlgebra ℚ_[l] L]
    {j : K →+* L} {I : Type} {G : I → Type} {N : I → Set (K × K)}
    {t : Data l q I G} {u : Fin m → Index q G N}

open II164 II166 II154 II159 II162
variable {R : Subring K}

open II157 II119

variable {T : Tags N G} {d : Pair l j T J} {C : Type} [Field C] [Algebra (ZMod l) C]
    {s : Columns l j G} {i : Fin s.count}

variable (g : Grid t j u M J) (a : Model t d) (gp : g.par = a.par)
    (r : LocalRows C g.columns.dim) (rep : Represents g a gp r)
    (w : Setup C q) [CharP C l]

def level0 (s : Columns l j G) (k : II150.Scalar s) := (s.index k.val).2.val = 0

def rawScalar (s : Columns l j G) (w : Setup C q) (k : II150.Scalar s) :=
  point s w.world k.val

theorem anchorCovers (i : Fin g.columns.count) (h : g.columns.order i = 0) :
    ∃ z, anchor g a gp z = i := by
  obtain ⟨⟨⟨b,x⟩,v,j⟩,rfl⟩ := (slot g a gp).surjective i
  rw [slot_order] at h
  have E : j = 0 := Fin.ext h
  subst j
  exact ⟨((b,v),x),rfl⟩

variable [CharP (O C) l] [IsAlgClosed C] [Algebra.IsAlgebraic (ZMod l) C]
include rep in
theorem genericLayerZero (loc : Local21 t w.world) (cop : Nat.Coprime q l)
    (co : Coherent w.a.pos a) :
    Function.Injective (eval₂Hom w.world.inc (fun k : {k // level0 g.columns k} =>
      rawScalar g.columns w k.val)) := by
  let s := g.columns
  choose e he using fun k : {k // level0 g.columns k} =>
    anchorCovers g a gp (s.index k.val.val).1 k.val.property
  have back (k : {k // level0 g.columns k}) :
      s.index.symm ⟨anchor g a gp (e k),⟨0,(g.layout _).2.1⟩⟩ = k.val.val := by
    apply s.index.injective
    rw [Equiv.apply_symm_apply]
    apply Sigma.ext (he k)
    have aux {a b : ℕ} (i : Fin a) (j : Fin b) (h : a = b) (v : i.val = j.val) :
        HEq i j := by subst b; exact heq_of_eq (Fin.ext v)
    apply aux
    · exact congrArg s.len (he k)
    · exact Eq.symm k.property
  have hinj : Function.Injective e := by
    intro i j h
    apply Subtype.ext
    apply Subtype.ext
    rw [← back i,← back j,h]
  have H := (genericZero g a gp r rep w loc cop co).comp (rename_injective e hinj)
  have E : eval₂Hom w.world.inc (fun k : {k // level0 g.columns k} =>
      rawScalar g.columns w k.val) =
      (eval₂Hom w.world.inc (baseX g a gp w)).comp (rename e).toRingHom := by
    ext k
    · simp
    · simp only [RingHom.comp_apply,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,rename_X,
        eval₂Hom_X',baseX,Function.comp_apply,project,rawScalar]
      exact congrArg (point s w.world) (back k).symm
  rw [E]
  exact H

def Upper (t : Data l q I G) (j : K →+* L) (N : I → Set (K × K))
    (hq : 2 ≤ q) (s : Setup C q) :=
  ∀ (T : Tags N G) (J : ℕ) (d : Pair l j T J) (a : Model t d), Coherent hq a →
  ∀ (m M : ℕ) (e : Fin m ↪ Window N G q T J), 0 < m → (∀ i, lab (e i).val ≤ M) →
  ∀ (g : Grid t j (fun i => (e i).val) M J) (gp : g.par = a.par)
    (r : LocalRows C g.columns.dim), Represents g a gp r →
    (MvPolynomial.aeval (R:=RatFunc C) r.coords).toRingHom.Finite →
    Function.Injective (eval₂Hom s.world.inc (fun k : {k // level0 g.columns k} =>
      rawScalar g.columns s k.val)) →
    scalarGeneric g.columns s.world
omit [CharP (O C) l] in
theorem scalar (hq : 2 ≤ q) (cop : Nat.Coprime q l) (loc : Local21 t w.world)
    (h : Upper t j N hq w) : II166.Scalar t j N hq w := by
  let : CharP (O C) l := (CharP.charP_iff_prime_eq_zero hp.out).mpr (by
    rw [← map_natCast w.world.c,CharP.cast_eq_zero,map_zero])
  intro T J d a co m M e hm he g gp r rep fin
  exact h T J d a co m M e hm he g gp r rep fin (genericLayerZero g a gp r rep w loc cop co)

variable [Algebra.IsAlgebraic ℚ K] [IsAlgClosed K] [IsAlgClosure ℚ_[l] L]
variable [Algebra K ℂ] [∀ i, Nonempty (G i)]
omit [CharP (O C) l] in
theorem main168 (t : Data l q I G) (N : I → Set (K × K))
    (j : K →+* L) (α : K) (mult : A1 C)
    (prop21 : 2 ≤ q → Nat.Coprime q l → tests C t → ∀ s : Setup C q, Local21 t s.world)
    (need : ∀ hq : 2 ≤ q, Nat.Coprime q l → tests C t →
      (∀ i, ∀ x ∈ N i, ‖j x.1‖ = 1 ∧ ‖j x.2‖ < 1) →
      ∀ s : Setup C q, Local21 t s.world → Upper t j N hq s) :
    Main t N C L j α := by
  apply II166.main166 t N j α mult prop21
  intro h c tests nodes s loc
  exact scalar s h c loc (need h c tests nodes s loc)
end II168
