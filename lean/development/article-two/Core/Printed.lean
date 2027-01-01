import Core.Format
import Core.Reduction
noncomputable section
namespace II108
open II105 II106 II107 Finset Filter
open scoped Classical
variable {K : Type} [Field K] [CharZero K] {l q : ℕ} [Fact l.Prime]
    {I : Type} {G : I → Type} {t : Data l q I G} {N : I → Set (K × K)}
    {α : K} {H : ℕ}
abbrev Window (N : I → Set (K × K)) (G : I → Type) (q : ℕ)
    (T : Finset (Σ b : Block N, G b.1)) (J : ℕ) :=
  {u : Index q G N // tag u ∈ T ∧ (jet u).order ≤ J}
def Cor312 (q : ℕ) (N : I → Set (K × K)) (F : ∀ b : Block N, G b.1 → Germ K) :=
  ∀ (T : Finset (Σ b : Block N, G b.1)) (J : ℕ),
    UniformContact (fun u : Window N G q T J => lab u.val) (fun u => series F u.val)
variable (s : Finset (Good t N α H)) (F : ∀ b : Block N, G b.1 → Germ K)
theorem zoneContact (ct : Cor312 q N F) : contactFixed s F := by
  let T := s.image (fun z => tag z.val)
  let J := s.sup (fun z => (jet z.val).order)
  have incl (u : Zone s) : tag u.val ∈ T ∧ (jet u.val).order ≤ J := by
    obtain ⟨z,hz,he,hj,hr,hw⟩ := u.property
    exact ⟨mem_image.mpr ⟨z,hz,he.symm⟩,(Nat.add_le_add (Nat.add_le_add hj hr) hw).trans
      (le_sup (f := fun z : Good t N α H => (jet z.val).order) hz)⟩
  let f : Zone s ↪ Window N G q T J :=
    ⟨fun u => ⟨u.val,incl u⟩,fun _ _ h => Subtype.ext (congrArg (fun w : Window N G q T J => w.val) h)⟩
  obtain ⟨B,h⟩ := ct T J
  exact ⟨B,fun m D L i => h m D L (i.trans f)⟩

variable [Algebra K ℂ] [Algebra.IsAlgebraic ℚ K]
theorem arithmetic43 (act : active t N) (hq : 2 ≤ q) (hl : Nat.Coprime q l)
    (hz : ‖algebraMap K ℂ α‖ < 1)
    (sol : ∀ b g, solves t b.1 b.2.val g (F b g)) (height : Height43 K)
    (P : MvPolynomial (Fin ((tower s act hq hl).size 0)) K) (hn : P ≠ 0) :
    arithmetic s F act hq hl P := by
  obtain ⟨E₀,n₀,ha,hx,_⟩ := fieldFor s P
  by_cases hd : 0 < P.totalDegree
  · obtain ⟨E,n,le,costs⟩ := height _ _ _ (formatTower s act hq hl hz) P hn hd E₀ n₀
    have mem : includesNodes s E := fun z h => ⟨le (hx z h).1,le (hx z h).2⟩
    obtain ⟨Y,b,c,hb,hY⟩ := model s F hq sol (paths t hq) E mem
    exact ⟨E,_,n,E.val.toRingHom,⟨α,le ha⟩,rfl,Y,b,c,hb,hY,fun _ => costs⟩
  · obtain ⟨Y,b,c,hb,hY⟩ := model s F hq sol (paths t hq) E₀ hx
    exact ⟨E₀,_,n₀,E₀.val.toRingHom,⟨α,ha⟩,rfl,Y,b,c,hb,hY,fun h => (hd h).elim⟩

theorem buildPrinted (act : active t N) (hq : 2 ≤ q) (hl : Nat.Coprime q l)
    (ha : 0 < ‖algebraMap K ℂ α‖) (hz : ‖algebraMap K ℂ α‖ < 1)
    (sol : ∀ b g, solves t b.1 b.2.val g (F b g)) (height : Height43 K)
    (contact : Cor312 q N F) : Build t N α F :=
  buildFrom F act hq hl ha hz sol (fun H S =>
    ⟨zoneContact S F contact,arithmetic43 S F act hq hl hz sol height⟩)

theorem conditionalMain (C L : Type) [Field C] [CharP C l] [IsAlgClosed C] [Algebra (ZMod l) C]
    [Algebra.IsAlgebraic (ZMod l) C] [NormedField L] [NormedAlgebra ℚ_[l] L]
    [IsAlgClosure ℚ_[l] L] [IsAlgClosed K] [∀ i, Nonempty (G i)]
    (t : Data l q I G) (N : I → Set (K × K)) (j : K →+* L) (α : K)
    (criterion : ∀ (E : Type) [Field E] [NumberField E] (a : E) σ s Z,
      ArithmeticCriterion q a σ s Z)
    (height : Height43 K)
    (contact : 2 ≤ q → Nat.Coprime q l → tests C t →
      (∀ i, ∀ x ∈ N i, ‖j x.1‖ = 1 ∧ ‖j x.2‖ < 1) →
      ∀ F : ∀ b : Block N, G b.1 → Germ K,
      (∀ b g, solves t b.1 b.2.val g (F b g)) → Cor312 q N F) :
    Main t N C L j α := by
  apply finish t N C L j α criterion
  intro hq hl test ha hz perm F sol
  exact buildPrinted F (activeOfTests t j test perm) hq hl ha hz sol height
    (contact hq hl test perm F sol)
