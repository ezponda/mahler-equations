import Core.Raw154
import Core.Rows154
import Core.Nodes120
noncomputable section
namespace II154
open II105 II106 II107 II108 II150 II151 II153 Finset
open scoped Classical
variable {K L : Type} [Field K] [CharZero K] [NormedField L]
    {l q m M J v w : ℕ} [hp : Fact l.Prime] [NormedAlgebra ℚ_[l] L]
    {j : K →+* L} {I : Type} {G : I → Type} {N : I → Set (K × K)}
    {t : Data l q I G} {u : Fin m → Index q G N}


open Polynomial II119
abbrev Tags (N : I → Set (K × K)) (G : I → Type) := Finset (Σ b : Block N, G b.1)
def vs (T : Tags N G) := insert 1 (T.image fun a => a.1.2.val.1)
def ws (T : Tags N G) := insert 0 (T.image fun a => a.1.2.val.2)
structure Pair (l : ℕ) [Fact l.Prime] [NormedAlgebra ℚ_[l] L] (j : K →+* L)
    (T : Tags N G) (J : ℕ) where
  P : Polynomial (base l j)
  Q : Polynomial (base l j)
  p : P.Monic
  q' : Q.Monic
  unit : IsUnit (P.coeff 0)
  nil : Q.map (residue l j) = X^Q.natDegree
  hv : ∀ x ∈ vs T, (X-C x)^(J+1) ∣ P.map (base l j).subtype
  hw : ∀ x ∈ ws T, (X-C x)^(J+1) ∣ Q.map (base l j).subtype

variable {T : Tags N G}
theorem pairExists [IsAlgClosed K] [Algebra.IsAlgebraic ℚ K] [IsAlgClosure ℚ_[l] L]
    (nodes : ∀ i, ∀ x ∈ N i, ‖j x.1‖ = 1 ∧ ‖j x.2‖ < 1)
    (T : Tags N G) (J : ℕ) : Nonempty (Pair l j T J) := by
  obtain ⟨P,Q,p,q',a,b,c,d⟩ := II120.lemma31 l j (vs T) (ws T) (by
    intro x h
    rcases mem_insert.mp h with rfl|h
    · simp
    obtain ⟨z,_,rfl⟩ := mem_image.mp h
    exact (nodes _ _ z.1.2.property).1) (by
    intro x h
    rcases mem_insert.mp h with rfl|h
    · simp
    obtain ⟨z,_,rfl⟩ := mem_image.mp h
    exact (nodes _ _ z.1.2.property).2) J J
  exact ⟨⟨P,Q,p,q',a,b,c,d⟩⟩
omit [CharZero K] in
theorem pos {P : Polynomial (base l j)} (p : P.Monic) (x : K)
    (h : (X-C x)^(J+1) ∣ P.map (base l j).subtype) : 0 < P.natDegree := by
  have e := natDegree_le_of_dvd h (p.map _).ne_zero
  rw [natDegree_pow,natDegree_X_sub_C,p.natDegree_map] at e
  omega
theorem Pair.p0 (d : Pair l j T J) : 0 < d.P.natDegree :=
  pos d.p 1 (d.hv 1 (mem_insert_self ..))
theorem Pair.q0 (d : Pair l j T J) : 0 < d.Q.natDegree :=
  pos d.q' 0 (d.hw 0 (mem_insert_self ..))

structure Model (t : Data l q I G) (d : Pair l j T J) where
  par : Parameters l j G
  V : ∀ b, par.v b + 1 = d.P.natDegree
  W : ∀ b, par.w b + 1 = d.Q.natDegree
  eval : ∀ b : Σ i, G i, ∀ x ∈ vs T, ∀ y ∈ ws T, ∀ F : Germ K,
    solves t b.1 (x,y) b.2 F → ∀ r ≤ J, ∀ s ≤ J, ∀ n : ℕ,
    PowerSeries.coeff n (hassePair r s F) =
      ∑ a : Fin d.P.natDegree, ∑ c : Fin d.Q.natDegree,
        (taylor x (X^a.val)).coeff r * (taylor y (X^c.val)).coeff s *
          (PowerSeries.coeff n (par.raw b a.val c.val)).val

theorem modelExists (hq : 2 ≤ q) (hl : Nat.Coprime q l) (d : Pair l j T J) :
    Nonempty (Model t d) := by
  choose f hf using fun b : Σ i, G i =>
    raw t b.1 b.2 hq hl j J (vs T) (ws T) d.P d.Q d.p d.q' d.p0 d.q0 d.hv d.hw
  refine ⟨⟨⟨fun _ => d.P.natDegree-1,fun _ => d.Q.natDegree-1,fun b a c =>
    if h : a < d.P.natDegree then
      if k : c < d.Q.natDegree then f b ⟨a,h⟩ ⟨c,k⟩ else 0 else 0⟩,
    fun _ => Nat.sub_add_cancel d.p0,fun _ => Nat.sub_add_cancel d.q0,?_⟩⟩
  intro b x hx y hy F sol r hr s hs n
  simpa only [dite_eq_left (Fin.isLt _)] using hf b x hx y hy F sol r hr s hs n
