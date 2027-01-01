import Core.Price159
noncomputable section
namespace II159
open II105 II106 II107 II108 II150 II151 II153 Finset PowerSeries
open scoped Classical
variable {K L : Type} [Field K] [CharZero K] [NormedField L]
    {l q m M J v w : ℕ} [hp : Fact l.Prime] [NormedAlgebra ℚ_[l] L]
    {j : K →+* L} {I : Type} {G : I → Type} {N : I → Set (K × K)}
    {t : Data l q I G} {u : Fin m → Index q G N}

open II154.Raw
variable {R : Subring K}

open II157 II119

open II154 II155 II156
variable {T : Tags N G} {d : Pair l j T J} {C : Type} [Field C] [Algebra (ZMod l) C]
    [CharP C l] [IsAlgClosed C]

def Represents (g : Grid t j u M J) (a : Model t d) (gp : g.par = a.par)
    (r : LocalRows C g.columns.dim) :=
  ∀ k, Presents C (circuit g a gp (g.columns.index k).1) (g.columns.index k).2.val (r.d k) (r.p k)

omit [IsAlgClosed C] in
theorem equations (g : Grid t j u M J) (a : Model t d) (gp : g.par = a.par)
    (hq : 2 ≤ q) (co : Coherent hq a) (r : LocalRows C g.columns.dim) (rep : Represents g a gp r)
    (k : Fin g.columns.dim) :
    algebraMap (Polynomial C) _ (r.d k) * reduced C g.columns k =
      germ (fun i => expand q (by omega) (reduced C g.columns i)) (r.p k) := by
  let i := (g.columns.index k).1
  let n : Fin (g.columns.len i) := (g.columns.index k).2
  have E := congrArg (fun z : TruncatedWittVector l (g.columns.len i) (PowerSeries C) =>
    z.coeff n) (execute g a gp i C hq co)
  simp only [WittVector.coeff_truncate] at E
  rw [evaluated C _ _ _ _ (rep k)]
  exact congrArg (fun z => algebraMap (Polynomial C) _ (r.d k) * z) E

structure Rest (g : Grid t j u M J) (s : Setup C q) (r : LocalRows C g.columns.dim) : Prop where
  fin : (MvPolynomial.aeval (R:=RatFunc C) r.coords).toRingHom.Finite
  scalar : scalarGeneric g.columns s.world
  density : dense (kernels g.columns s.world (r.sys 0))
  translation : kernels g.columns s.world (r.sys 0) ⊆ stabilizer g.columns s.world

def Missing (a : Model t d) (s : Setup C q) :=
  ∀ (m M : ℕ) (e : Fin m ↪ Window N G q T J), 0 < m → (∀ i, lab (e i).val ≤ M) →
  ∀ (g : Grid t j (fun i => (e i).val) M J) (gp : g.par = a.par)
    (r : LocalRows C g.columns.dim), Represents g a gp r → Rest g s r

omit [IsAlgClosed C] in
theorem build (hq : 2 ≤ q) (a : Model t d) (co : Coherent hq a) (s : Setup C q)
    (need : Missing a s) : II156.Task a s := by
  obtain ⟨B,h⟩ := fits t a
  refine ⟨B,?_⟩
  intro m M e hm he g gp
  have sub : activeBlocks (fun i => (e i).val) ⊆ projected T := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact mem_image.mpr ⟨tag (e i).val,(e i).property.1,rfl⟩
  choose D P h0 hd hP rep using fun k => II159.clear C _ (h g gp sub (g.columns.index k).1)
    _ (g.columns.index k).2.isLt
  let r : LocalRows C g.columns.dim := ⟨D,P,fun i => (h0 i).trans_ne one_ne_zero⟩
  have H := need m M e hm he g gp r rep
  exact ⟨⟨r,fun i => ⟨hd i,hP i⟩,equations g a gp hq co r rep,H.fin,H.scalar,H.density,H.translation⟩⟩

variable [Algebra K ℂ] [Algebra.IsAlgebraic ℚ K] [IsAlgClosed K]
    [Algebra.IsAlgebraic (ZMod l) C] [IsAlgClosure ℚ_[l] L] [∀ i, Nonempty (G i)]
theorem main159 (t : Data l q I G) (N : I → Set (K × K))
    (j : K →+* L) (α : K) (mult : A1 C)
    (prop21 : 2 ≤ q → Nat.Coprime q l → tests C t → ∀ s : Setup C q, Local21 t s.world)
    (need : ∀ hq : 2 ≤ q, Nat.Coprime q l → tests C t →
      (∀ i, ∀ x ∈ N i, ‖j x.1‖ = 1 ∧ ‖j x.2‖ < 1) →
      ∀ s : Setup C q, Local21 t s.world → ∀ (T : Tags N G) (J : ℕ),
      ∀ d : Pair l j T J, ∀ a : Model t d, Coherent hq a → Missing a s) :
    Main t N C L j α := by
  apply main157 t N j α mult prop21
  intro h c tests nodes s loc T J d a co
  exact build h a co s (need h c tests nodes s loc T J d a co)
