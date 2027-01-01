import Core.Choice154
import Core.Rank154
import Core.Ghost154
noncomputable section
namespace II154
open II105 II106 II107 II108 II150 II151 II153 Finset
open scoped Classical
variable {K L : Type} [Field K] [CharZero K] [NormedField L]
    {l q m M J v w : ℕ} [hp : Fact l.Prime] [NormedAlgebra ℚ_[l] L]
    {j : K →+* L} {I : Type} {G : I → Type} {N : I → Set (K × K)}
    {t : Data l q I G} {u : Fin m → Index q G N}

variable {T : Tags N G} {d : Pair l j T J}
theorem rows (g : Grid t j u M J) (a : Model t d) (gp : g.par = a.par)
    (tags : ∀ i, tag (u i) ∈ T) (orders : ∀ i, (jet (u i)).order ≤ J)
    (inj : Function.Injective u) (F : ∀ b : Block N, G b.1 → Germ K)
    (sol : ∀ b f, solves t b.1 b.2.val f (F b f)) :
    Nonempty (Rows g (fun i => series F (u i))) := by
  obtain ⟨A,expan,dual⟩ := euler (K:=K) J
  have nv : ∀ k, (node (u k)).1 ∈ vs T := fun k =>
    mem_insert_of_mem (mem_image.mpr ⟨tag (u k),tags k,rfl⟩)
  have nw : ∀ k, (node (u k)).2 ∈ ws T := fun k =>
    mem_insert_of_mem (mem_image.mpr ⟨tag (u k),tags k,rfl⟩)
  choose pin ok using hit g (v:=d.P.natDegree) (w:=d.Q.natDegree)
    (by rw [gp]; exact a.V) (by rw [gp]; exact a.W)
  refine ⟨⟨mat pin (fun k => weight A (u k)),support g pin _ ok,?_,?_⟩⟩
  · have R := rank g _ _ (d.p.map _) (d.q'.map _)
      (by rw [d.p.natDegree_map]; exact d.p0) (by rw [d.q'.natDegree_map]; exact d.q0)
      _ _ d.hv d.hw nv nw orders inj A dual
    rw [d.p.natDegree_map,d.q'.natDegree_map] at R
    exact R pin ok
  intro k
  rw [contract]
  simp only [pinned g k _ _ (ok k _),gp]
  let z := u k
  let Y (b : Box J d.P.natDegree d.Q.natDegree) := PowerSeries.mk fun n : ℕ =>
    (n.choose b.1.val : K) * (PowerSeries.coeff n (a.par.raw (blk z) b.2.1.val b.2.2.val)).val
  suffices e : plain F z = ∑ b, PowerSeries.C (weight A z b) * Y b by
    change PowerSeries.expand (lab z) z.property.1.ne' (plain F z) = _
    rw [e,map_sum]
    simp only [map_mul,PowerSeries.expand_C]
    rfl
  have H := orders k
  change (jet z).order ≤ J at H
  unfold Jet.order at H
  ext n
  change PowerSeries.coeff n (theta^[(jet z).1] (hassePair (jet z).2.1 (jet z).2.2
    (F z.val.1 z.val.2.1))) = _
  rw [coeff_theta_iterate,expan _ (by omega)]
  have ev := a.eval (blk z) _ (nv k) _ (nw k) _ (sol z.val.1 z.val.2.1)
    (jet z).2.1 (by omega) (jet z).2.2 (by omega) n
  rw [ev,sum_mul]
  simp only [map_sum,PowerSeries.coeff_C_mul,Y,PowerSeries.coeff_mk,
    Fintype.sum_prod_type,weight,mul_sum]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro b _
  apply sum_congr rfl
  intro c _
  ring

variable {C Ω E : Type} [Field C] [Field Ω] [Field E] [Algebra (ZMod l) C]
def Ready (a : Model t d) (w : World C Ω E) :=
  ∃ δB : CostPoly, ∀ (m D M : ℕ) (e : Fin m ↪ Window N G q T J),
    0 < m → 2 ≤ D → (∀ i, lab (e i).val ≤ M) →
    ∀ g : Grid t j (fun i => (e i).val) M J, g.par = a.par →
      Nonempty (Geometry g w δB D)

def Remaining (t : Data l q I G) (w : World C Ω E) (j : K →+* L)
    (N : I → Set (K × K)) :=
  ∀ (T : Tags N G) (J : ℕ), ∀ d : Pair l j T J,
    Nonempty (Model t d) → ∃ a : Model t d, Ready a w

variable [CharP C l] [IsAlgClosed C] [Algebra K ℂ] [Algebra.IsAlgebraic ℚ K] [IsAlgClosed K]
    [Algebra.IsAlgebraic (ZMod l) C] [IsAlgClosure ℚ_[l] L] [∀ i, Nonempty (G i)]
theorem main154 (t : Data l q I G) (w : World C Ω E) (N : I → Set (K × K))
    (j : K →+* L) (α : K) (mult : A1 C)
    (prop21 : 2 ≤ q → Nat.Coprime q l → tests C t → Local21 t w)
    (need : 2 ≤ q → Nat.Coprime q l → tests C t →
      (∀ i, ∀ x ∈ N i, ‖j x.1‖ = 1 ∧ ‖j x.2‖ < 1) → Remaining t w j N) :
    Main t N C L j α := by
  apply main153 t w N j α mult prop21
  intro hq cop h nodes F sol T J
  obtain ⟨d⟩ := pairExists (l:=l) nodes T J
  obtain ⟨a,B,geom⟩ := need hq cop h nodes T J d (modelExists hq cop d)
  refine ⟨a.par,B,?_⟩
  intro m D M e hm hD hM g gp
  refine ⟨rows g a gp (fun i => (e i).property.1) (fun i => (e i).property.2)
    ?_ F sol,geom m D M e hm hD hM g gp⟩
  exact fun _ _ he => e.injective (Subtype.ext he)
