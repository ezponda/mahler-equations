import CandidateII.Joint.LongGeneric
import Core.Main204

/-!
# The contact bound under the longer test

Article II, Corollary 5.13 (`ext:longer-test`), last paragraph of the proof: "Once independence of the reduced
coordinates is established, the contact estimate uses no further part of (K2)."

* `contact_of_task`: Corollary 3.12, in the uniform form `II108.Cor312` that the Main Theorem uses, from the data
  collected in `II156.Task`: finiteness, scalar genericity, density of the kernels and translation of the
  locus. No local condition enters. The constants are those of the stable proof.
* `contact_long`: the same bound from the hypotheses of the longer test.

Uses the commutative algebra of OpenAI's library through Theorem A.1 (`II204.provider`).
-/

set_option autoImplicit false

noncomputable section
namespace CandidateII.Joint.Long
open II105 II106 II107 II108 II150 II151 II153 II154 II155 II156 II157 II159 Finset
open scoped Classical

variable {K L : Type} [Field K] [CharZero K] [NormedField L]
    {l q : ℕ} [hp : Fact l.Prime] [NormedAlgebra ℚ_[l] L]
    {j : K →+* L} {I : Type} {G : I → Type} {N : I → Set (K × K)}
    {t : Data l q I G}
variable {C : Type} [Field C] [Algebra (ZMod l) C] [CharP C l] [IsAlgClosed C] [IsAlgClosure ℚ_[l] L]

set_option maxHeartbeats 1000000 in
/-- **Corollary 3.12 from genericity.** If for each finite list of blocks and each order the reduced system
is finite, its scalar coordinates are independent, the kernels of its iterates are dense and stabilize the
locus (`II156.Task`), the contact bound holds. Uses: OpenAI library. -/
theorem contact_of_task [Algebra.IsAlgebraic ℚ K] [IsAlgClosed K]
    (t : Data l q I G) (j : K →+* L) (N : I → Set (K × K))
    (F : ∀ b : Block N, G b.1 → Germ K) (hq : 2 ≤ q) (cop : Nat.Coprime q l) (s : Setup C q)
    (nodes : ∀ i, ∀ x ∈ N i, ‖j x.1‖ = 1 ∧ ‖j x.2‖ < 1)
    (sol : ∀ b g, solves t b.1 b.2.val g (F b g))
    (task : ∀ (T : Tags N G) (J : ℕ) (d : Pair l j T J) (a : Model t d), Coherent hq a → Task a s) :
    Cor312 q N F := by
  have unitq : (q : C) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff C l]
    exact hp.out.coprime_iff_not_dvd.mp cop.symm
  intro T J
  obtain ⟨d⟩ := pairExists (l := l) nodes T J
  obtain ⟨a, co⟩ := coherent (t := t) hq d
  obtain ⟨B, build⟩ := task T J d a co
  obtain ⟨R, hR⟩ := II156.price l B (high t T)
  let b := ∑ x ∈ projected T, Grid.width J a.par x
  let c := (projected T).sup (Grid.branches t) + 1
  let nB : CostPoly := boxPoly l b c
  let dB : CostPoly := MvPolynomial.X 1 + MvPolynomial.X 2
  let δB : CostPoly := boxPoly l b c + 2 + R
  refine ⟨II151.price q nB dB δB, ?_⟩
  intro m D M e hm hD hM P nz deg
  let u := fun i => (e i).val
  have pos : 0 < M := lt_of_lt_of_le (u ⟨0, hm⟩).property.1 (hM _)
  have sub : activeBlocks u ⊆ projected T := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := mem_image.mp hx
    exact mem_image.mpr ⟨tag (u i), (e i).property.1, rfl⟩
  obtain ⟨g, gp⟩ := Grid.existsGrid t u J a.par hM
  obtain ⟨z⟩ := build m M e hm hM g gp
  obtain ⟨r⟩ := rows g a gp (fun i => (e i).property.1) (fun i => (e i).property.2)
    (fun _ _ he => e.injective (Subtype.ext he)) F sol
  have dim := g.dimension _ sub
  rw [gp] at dim
  have dim' : ((g.columns.dim + 1 : ℕ) : ℝ) ≤ II150.cost nB (lab ∘ u) D M :=
    (Nat.cast_le.mpr (Nat.add_le_add_right dim 1)).trans (boxBound l b c (lab ∘ u) pos)
  -- the presentation of the reduced system with one common degree
  let Λ := limit l B (high t T) M
  have hΛ : 0 < Λ := by
    have := hp.out.pos
    unfold Λ limit cap
    positivity
  let sys := z.r.sys Λ
  have delta : 2 ≤ sys.Δ := Nat.le_add_left _ _
  have system : II108.FiniteSystem q g.columns.dim sys.Δ (reduced C g.columns) sys.den sys.num :=
    z.r.finite Λ _ (by have := s.a.pos; omega)
      (fun i => ⟨(z.degree i).1.trans (within g T sub B i), (z.degree i).2.trans (within g T sub B i)⟩)
      z.eq z.fin
  have mapSize : Real.log sys.Δ ≤ II150.cost δB (lab ∘ u) D M := by
    apply (overhead g.columns.dim Λ hΛ).trans
    simp only [δB, II150.cost, map_add, map_ofNat]
    exact add_le_add (add_le_add dim' le_rfl) (hR (D := D) (lab ∘ u) pos)
  -- genericity of the reduced tuple
  have full : dense (stabilizer g.columns s.world) := by
    intro Q hQ
    exact z.density Q fun x hx => hQ x (z.translation hx)
  let k := Nat.log l M
  have degree : 2 ≤ l ^ k * D := hD.trans (Nat.le_mul_of_pos_left _ (pow_pos hp.out.pos _))
  have cap := II204.provider (C := C) q g.columns.dim (l ^ k * D) sys.Δ (reduced C g.columns) sys.den sys.num
    hq unitq (g.positive hm) degree delta (spread g.columns s.world full) system
  -- return to characteristic zero
  let pull := ghostPull g.columns r.A
  have pn : pull P ≠ 0 := fun h => nz (faithful _ _ r.onto (h.trans (map_zero pull).symm))
  obtain ⟨n, hn, h⟩ := returnOrder (b := explicitBound q g.columns.dim (l ^ k * D) sys.Δ)
    (primitive g.columns (pull P) pn (degreePull _ _ k D g.lengthBound P deg)) cap
  rw [agrees _ _ _ r.evaluation] at h
  refine ⟨n, h, le_trans (Real.log_le_log (by positivity) ?_)
    (budget (D := D) (M := M) (ns := lab ∘ u) hq degree delta dim' ?_ mapSize)⟩
  · exact add_le_add le_rfl (Nat.cast_le.mpr hn)
  · simpa [dB, II150.cost, k] using logPull (l := l) (Nat.pow_log_le_self l pos.ne') hD

variable [Algebra.IsAlgebraic (ZMod l) C]

/-- **Corollary 3.12 under the longer test** (proof of Corollary 5.13). Uses: OpenAI library. -/
theorem contact_long [Algebra.IsAlgebraic ℚ K] [IsAlgClosed K]
    (t : Data l q I G) (j : K →+* L) (N : I → Set (K × K))
    (F : ∀ b : Block N, G b.1 → Germ K) (hq : 2 ≤ q) (cop : Nat.Coprime q l)
    (tests : testsLong C t) (s : Setup C q)
    (nodes : ∀ i, ∀ x ∈ N i, ‖j x.1‖ = 1 ∧ ‖j x.2‖ < 1)
    (sol : ∀ b g, solves t b.1 b.2.val g (F b g)) : Cor312 q N F := by
  let : CharP (O C) l := (CharP.charP_iff_prime_eq_zero hp.out).mpr (by
    rw [← map_natCast s.world.c, CharP.cast_eq_zero, map_zero])
  have nonzero := nonzeroWeights_of_tests tests
  refine contact_of_task (C := C) t j N F hq cop s nodes sol ?_
  intro T J d a co
  refine II159.build hq a co s ?_
  intro m M e hm he g gp r rep
  have loc := localChain_of_tests (1 < d.Q.natDegree) hq cop tests s
  have fin := II161.systemFinite g a gp r rep cop nonzero
  have gen := II169.generic g a gp r rep s loc cop nonzero co
  exact ⟨fin, gen, II164.liftDensity g a gp r rep s cop nonzero (II166.firstLevel g a gp r rep s loc.kernel cop),
    II162.translate g a gp r rep s co cop nonzero gen⟩

end CandidateII.Joint.Long
