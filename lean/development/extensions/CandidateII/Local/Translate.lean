import CandidateII.Joint.LongLift

/-!
# Translation of the locus (Article II, Lemma 3.11, `norm:translate`)

Printed statement: if the scalar projection `πX` is generic on `G_0` over `Ω`, then for every `r ≥ 1` the locus
of `X` over `Ω` is invariant under translation by `K_r`. The hypotheses of Section 3 that the proof uses are
`a, b ≠ 0`, `gcd(q, ℓ) = 1` and the equation `X = Φ(σX)`.

`locus_translate` proves it for the actual reduced system of a finite list of blocks, orders and derivatives
(`r`, with `Represents g a gp r`, as in Lemma 3.10): `point g.columns w.world` is `X`, `locus` is the set of
common zeros in `𝓛` of the polynomials over `Ω` that vanish at `X`, `II150.step` is the map `z ↦ L(σz)`, and
`K_r` is the set of the `k` with `(L ∘ σ)^[r] k = 0`. Invariance is stated as an equivalence, so translation by
`k` maps the locus onto itself. The Witt sum is `plus`.

`Coherent w.a.pos a` says that the parameter columns of the model satisfy the column equation (`norm:column`);
such a model exists for every list (`II157.coherent`).

Difference: none in the hypotheses. The case `r = 0` is included. The points of the locus are taken in `𝓛`.

No external input.
-/

set_option autoImplicit false

noncomputable section
namespace CandidateII.Local
open II105 II106 II108 II150 II151 II153 II154 II155 II156 II157 II159 II161 II162 MvPolynomial
open CandidateII.Joint.Long (NonzeroWeights)
open scoped Classical

variable {K L : Type} [Field K] [CharZero K] [NormedField L]
    {l q m M J : ℕ} [hp : Fact l.Prime] [NormedAlgebra ℚ_[l] L]
    {j : K →+* L} {I : Type} {G : I → Type} {N : I → Set (K × K)}
    {t : Data l q I G} {u : Fin m → Index q G N}
    {T : Tags N G} {d : Pair l j T J} {C : Type} [Field C] [Algebra (ZMod l) C] [CharP C l]

omit hp [Algebra (ZMod l) C] [CharP C l] in
/-- `a ≠ 0` and `b ≠ 0` at all sites give `Ā_c B̄_c ≠ 0`. -/
theorem nonzeroWeights_of_sites (w : Setup C q)
    (hab : ∀ i m, valid l q m → weightAt w.world m (t.A i) ≠ 0 ∧ weightAt w.world m (t.B i) ≠ 0) :
    NonzeroWeights C t := by
  have v : valid l q 1 := ⟨one_pos, Nat.coprime_one_left _⟩
  have non (P : Polynomial ℚ) (hP : weightAt w.world 1 P ≠ 0) : red C P ≠ 0 := by
    intro e
    apply hP
    simp [weightAt, e]
  exact fun i => mul_ne_zero (non _ (hab i 1 v).1) (non _ (hab i 1 v).2)

/-- **Lemma 3.11** (`norm:translate`): if the scalar coordinates are generic, the locus of `X` over `Ω` is
invariant under translation by the kernel `K_r` of the `r`-th iterate. -/
theorem locus_translate (g : Grid t j u M J) (a : Model t d) (gp : g.par = a.par)
    (r : LocalRows C g.columns.dim) (rep : Represents g a gp r) (w : Setup C q)
    (co : Coherent w.a.pos a) (cop : Nat.Coprime q l)
    (hab : ∀ i m, valid l q m → weightAt w.world m (t.A i) ≠ 0 ∧ weightAt w.world m (t.B i) ≠ 0)
    (gen : scalarGeneric g.columns w.world) (n : ℕ) (k : Fin g.columns.dim → O C)
    (hk : (II150.step g.columns w.world (r.sys 0))^[n] k = 0) (z : Fin g.columns.dim → E C) :
    plus g.columns z (w.world.inc ∘ k) ∈ locus g.columns w.world ↔ z ∈ locus g.columns w.world := by
  have zero : II150.step g.columns w.world (r.sys 0) 0 = 0 := by
    funext i
    have e : (w.world.σ ∘ (0 : Fin g.columns.dim → O C)) = 0 := funext fun _ => map_zero _
    simp only [II150.step, e, sub_self]
    exact WittVector.zero_coeff _ _ _
  have hs : k ∈ stabilizer g.columns w.world := by
    apply CandidateII.Joint.Long.II162.translate g a gp r rep w co cop (nonzeroWeights_of_sites w hab) gen
    exact ⟨n + 1, n.succ_pos, by rw [Function.iterate_succ_apply', hk, zero]⟩
  refine ⟨fun hz P hP => ?_, fun hz => hs z hz⟩
  have hX : point g.columns w.world ∈ locus g.columns w.world := fun _ h => h
  have refl := reflect g.columns w.world.inc (point g.columns w.world) k (fun Q hQ => hs _ hX Q hQ)
  obtain ⟨Q, rfl⟩ := surj g.columns k P
  rw [eval_trans] at hP ⊢
  exact hz Q ((refl Q).mp hP)

end CandidateII.Local
