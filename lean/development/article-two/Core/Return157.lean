import Core.Test157
import Core.Unique157
import Core.MatrixMore157
noncomputable section
namespace II157
open II105 II106 II107 II108 II150 II151 II153 Finset PowerSeries
open scoped Classical
variable {K L : Type} [Field K] [CharZero K] [NormedField L]
    {l q m M J v w : ℕ} [hp : Fact l.Prime] [NormedAlgebra ℚ_[l] L]
    {j : K →+* L} {I : Type} {G : I → Type} {N : I → Set (K × K)}
    {t : Data l q I G} {u : Fin m → Index q G N}

open II154.Raw
variable {R : Subring K}

open II154 II119 II156
variable {T : Tags N G} {d : Pair l j T J}
theorem recover (hq : 2 ≤ q) (i : I) (g : G i)
    (Y : Rect d.P d.Q → PowerSeries (base l j)) (solY : col j d.P d.Q t i g hq Y)
    (x : K × K) (vx : x.1 ∈ vs T) (wx : x.2 ∈ ws T) (F : Germ K)
    (sol : solves t i x g F) :
    ∀ r ≤ J, ∀ s ≤ J, hassePair r s F =
      ∑ a, test d.P d.Q x r s a * PowerSeries.map (base l j).subtype (Y a) := by
  let Z := PowerSeries.map (base l j).subtype ∘ Y
  let W := test d.P d.Q x
  apply matchesJets t i g hq x F sol J (fun r s => ∑ a, W r s a * Z a)
  · intro r s
    simp only [map_sum,W,test,Z,Function.comp_apply,coeff_C_mul,coeff_map,solY.1,map_zero,mul_zero,sum_const_zero]
  intro r hr s hs
  have E := solY.2
  conv_lhs =>
    arg 2
    ext a
    unfold Z
    rw [E]
  unfold W
  conv_lhs => simp only [mul_add,mul_sum,sum_add_distrib]
  rw [testSeed d.P d.Q d.p0 d.q0 x,sum_comm]
  congr 1
  apply sum_congr rfl
  intro u _
  rw [sum_comm]
  simp only [← mul_assoc,← sum_mul]
  simp_rw [testBranch d.P d.Q t i d.p d.p0 d.q' d.q0 x (d.hv _ vx) (d.hw _ wx) r s hr hs]
  split_ifs <;>
    simp only [Z,test,add_mul,add_zero,sum_add_distrib,map_sum,map_mul,
      expand_C,mul_sum,mul_assoc,Function.comp_apply]

def Coherent (hq : 2 ≤ q) (a : Model t d) :=
  ∀ b : Σ i, G i, col j d.P d.Q t b.1 b.2 hq
    (fun z => a.par.raw b z.1.val z.2.val)

theorem coherent (hq : 2 ≤ q) (d : Pair l j T J) :
    ∃ a : Model t d, Coherent hq a := by
  choose Y hY using fun b : Σ i, G i => column j d.P d.Q t b.1 b.2 hq
  let par : Parameters l j G :=
    ⟨fun _ => d.P.natDegree-1,fun _ => d.Q.natDegree-1,fun b a c =>
      if h : a < d.P.natDegree then
        if k : c < d.Q.natDegree then Y b (⟨a,h⟩,⟨c,k⟩) else 0 else 0⟩
  have E (b) (z : Rect d.P d.Q) : par.raw b z.1.val z.2.val = Y b z := by
    simp [par]
  refine ⟨⟨par,fun _ => Nat.sub_add_cancel d.p0,fun _ => Nat.sub_add_cancel d.q0,?_⟩,?_⟩
  · intro b x hx y hy F sol r hr s hs n
    rw [recover hq b.1 b.2 (Y b) (hY b) (x,y) hx hy F sol r hr s hs]
    simp only [Fintype.sum_prod_type,map_sum,test,coeff_C_mul,coeff_map,
      Subring.subtype_apply,par,dite_eq_left (Fin.isLt _),mon]
  · intro b
    simpa only [E] using hY b

open II155
variable {C : Type} [Field C] [Algebra (ZMod l) C] [CharP C l] [IsAlgClosed C]
    [Algebra K ℂ] [Algebra.IsAlgebraic ℚ K] [IsAlgClosed K]
    [Algebra.IsAlgebraic (ZMod l) C] [IsAlgClosure ℚ_[l] L] [∀ i, Nonempty (G i)]
theorem main157 (t : Data l q I G) (N : I → Set (K × K))
    (j : K →+* L) (α : K) (mult : A1 C)
    (prop21 : 2 ≤ q → Nat.Coprime q l → tests C t → ∀ s : Setup C q, Local21 t s.world)
    (need : ∀ hq : 2 ≤ q, Nat.Coprime q l → tests C t →
      (∀ i, ∀ x ∈ N i, ‖j x.1‖ = 1 ∧ ‖j x.2‖ < 1) →
      ∀ s : Setup C q, Local21 t s.world → ∀ (T : Tags N G) (J : ℕ),
      ∀ d : Pair l j T J, ∀ a : Model t d, Coherent hq a → II156.Task a s) :
    Main t N C L j α := by
  apply main156 t N j α mult prop21
  intro h c tests nodes s loc T J d _
  obtain ⟨a,ha⟩ := coherent (t:=t) h d
  exact ⟨a,need h c tests nodes s loc T J d a ha⟩
