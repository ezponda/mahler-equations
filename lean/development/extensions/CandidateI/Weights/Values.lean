import CandidateI.Weights.Independence
import CandidateI.ValuePlaceMain
import CandidateI.MovedPointsRoots

/-!
# Corollary 16.10 (`valrotations`): from the rank of the weights to the values

* `Phi Ω β z`: the series `Φ_β(z)` in a normed field `Ω`.
* `rotWeight`: the coefficients of `Φ_β(ζ z^m)`, `m ∣ L`, `ζ^M = 1`, as a weight (W) of Theorem B with
  modulus `LM` and no exponent residues.
* `value_eq`: the value of its series at `α` is `Φ_β(ζ α^m)`.
* `rank_eq`: the dimension of Theorem B for this family is the one of `finrank_rot`.
* `trdeg_values`: the printed formula from the first equality of Theorem B, in any field where
  Theorem B is available.
-/

set_option autoImplicit false

namespace CandidateI.Weights
noncomputable section
open Finset ArticleI

variable {S : Alphabet}

/-- `Φ_β(z) = ∑_{n ≥ 1} ∏_{p : β_p > 0} ν_p(n)^{β_p} z^n`, in a normed field. -/
def Phi (Ω : Type) [NormedField Ω] (β : S → ℕ) (z : Ω) : Ω :=
  ∑' n : ℕ, if n = 0 then 0 else (∏ p : S with 0 < β p, (n.factorization p : Ω) ^ β p) * z ^ n

/-- The polynomial `∏_p (x_p - ν_p(m))^{β_p}`. -/
def shifted (β : S → ℕ) (m : ℕ) : MvPolynomial S K :=
  ∏ p : S, (MvPolynomial.X p - MvPolynomial.C (m.factorization p : K)) ^ β p

/-- The coefficients of `Φ_β(ζ z^m)` as a weight (W). -/
def rotWeight {L M : ℕ} (hL : 0 < L) (hM : 0 < M) (β : S → ℕ) (m : ℕ) (ζ : K) :
    I6B.Weight S (L * M) 1 (shifted β m).totalDegree where
  indexPos := Nat.mul_pos hL hM
  maskPos := one_pos
  A r _ := if m ∣ r.val then MvPolynomial.C (ζ ^ (r.val / m)) * shifted β m else 0
  bound r _ := by
    split_ifs
    · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      rw [MvPolynomial.totalDegree_C, zero_add]
    · rw [MvPolynomial.totalDegree_zero]
      exact Nat.zero_le _

theorem rotWeight_seq (hS : PrimeSet S) {L M : ℕ} (hL : 0 < L) (hM : 0 < M) (β : S → ℕ) {m : ℕ}
    (d : m ∣ L) {ζ : K} (hζ : ζ ^ M = 1) (n : ℕ+) :
    (rotWeight hL hM β m ζ).seq n = rot S K β m ζ n := by
  have hm : 0 < m := Nat.pos_of_dvd_of_pos d hL
  have eval_shift : MvPolynomial.eval (fun g : S => (I6B.ν n g : K)) (shifted β m) =
      poly S K β m n := by
    unfold shifted poly
    rw [map_prod]
    refine Finset.prod_congr rfl fun p _ => ?_
    rw [map_pow, map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C, I6B.ν,
      ← Nat.factorization_def n (hS p p.property)]
  unfold I6B.Weight.seq rot rotWeight
  rw [ite_eq_right n.ne_zero]
  change MvPolynomial.eval _ (if m ∣ (n : ℕ) % (L * M) then
    MvPolynomial.C (ζ ^ ((n : ℕ) % (L * M) / m)) * shifted β m else 0) = _
  have dLM : m ∣ L * M := d.trans (dvd_mul_right _ _)
  have iff : m ∣ (n : ℕ) % (L * M) ↔ m ∣ (n : ℕ) := Nat.dvd_mod_iff dLM
  by_cases h : m ∣ (n : ℕ)
  · rw [ite_eq_left (iff.2 h), ite_eq_left h, map_mul, MvPolynomial.eval_C, eval_shift]
    congr 1
    have c : (n : ℕ) % (L * M) / m ≡ (n : ℕ) / m [MOD M] := by
      apply Nat.ModEq.mul_left_cancel' hm.ne'
      rw [Nat.mul_div_cancel' h, Nat.mul_div_cancel' (iff.2 h)]
      exact (Nat.mod_modEq _ _).of_dvd (Nat.mul_dvd_mul_right d M)
    rw [pow_eq_pow_mod _ hζ, pow_eq_pow_mod ((n : ℕ) / m) hζ, c]
  · rw [ite_eq_right (fun k => h (iff.1 k)), ite_eq_right h, map_zero]

theorem rotWeight_zero {L M : ℕ} (hL : 0 < L) (hM : 0 < M) (β : S → ℕ) (m : ℕ) (ζ : K) :
    (rotWeight hL hM β m ζ).seq 0 = 0 := by
  unfold I6B.Weight.seq
  exact ite_eq_left rfl

/-- The product over `β_p > 0` is the product over all `p`, since `x^0 = 1`. -/
theorem prod_support {R : Type*} [CommMonoid R] (β : S → ℕ) (x : S → R) :
    ∏ p : S with 0 < β p, x p ^ β p = ∏ p : S, x p ^ β p := by
  refine Finset.prod_filter_of_ne fun p _ h => ?_
  rcases Nat.eq_zero_or_pos (β p) with z | z
  · exact absurd (by rw [z, pow_zero]) h
  · exact z

section Values
variable {Ω : Type} [NormedField Ω]

/-- The term of `Φ_β(ζ α^m)` of index `n` is the term of index `mn` of the series of `rotWeight`. -/
theorem term_eq (hS : PrimeSet S) (φ : K →+* Ω) {L M : ℕ} (hL : 0 < L) (hM : 0 < M) (β : S → ℕ)
    {m : ℕ} (d : m ∣ L) {ζ : K} (hζ : ζ ^ M = 1) (α : K) (n : ℕ) :
    φ ((rotWeight hL hM β m ζ).seq (m * n)) * φ α ^ (m * n) =
      if n = 0 then 0 else
        (∏ p : S with 0 < β p, (n.factorization p : Ω) ^ β p) * (φ ζ * φ α ^ m) ^ n := by
  have hm : 0 < m := Nat.pos_of_dvd_of_pos d hL
  by_cases z : n = 0
  · subst z
    rw [mul_zero, rotWeight_zero, map_zero, zero_mul, ite_eq_left rfl]
  · have hn : 0 < n := Nat.pos_of_ne_zero z
    have e : (rotWeight hL hM β m ζ).seq (m * n) = if m ∣ m * n then ζ ^ (m * n / m) *
        ∏ p : S, (((m * n).factorization p : K) - (m.factorization p : K)) ^ β p else 0 :=
      rotWeight_seq hS hL hM β d hζ ⟨m * n, Nat.mul_pos hm hn⟩
    have f (p : S) : φ ((((m * n).factorization p : K) - (m.factorization p : K)) ^ β p) =
        (n.factorization p : Ω) ^ β p := by
      rw [Nat.factorization_mul hm.ne' z, Finsupp.add_apply, Nat.cast_add, add_sub_cancel_left,
        map_pow, map_natCast]
    rw [e, ite_eq_right z, prod_support, ite_eq_left (dvd_mul_right m n),
      Nat.mul_div_cancel_left _ hm, map_mul, map_pow, map_prod, mul_pow, ← pow_mul,
      Finset.prod_congr rfl fun p _ => f p]
    ring

theorem value_eq (hS : PrimeSet S) (φ : K →+* Ω) {L M : ℕ} (hL : 0 < L) (hM : 0 < M) (β : S → ℕ)
    {m : ℕ} (d : m ∣ L) {ζ : K} (hζ : ζ ^ M = 1) (α : K) {y : Ω}
    (h : HasSum (fun n => φ ((rotWeight hL hM β m ζ).seq n) * φ α ^ n) y) :
    y = Phi Ω β (φ ζ * φ α ^ m) := by
  have hm : 0 < m := Nat.pos_of_dvd_of_pos d hL
  have inj : Function.Injective fun n : ℕ => m * n := fun a b e => Nat.eq_of_mul_eq_mul_left hm e
  have out : ∀ n, n ∉ Set.range (fun n : ℕ => m * n) →
      φ ((rotWeight hL hM β m ζ).seq n) * φ α ^ n = 0 := by
    intro n hn
    by_cases z : n = 0
    · exact absurd ⟨0, by simp [z]⟩ hn
    have e : (rotWeight hL hM β m ζ).seq n = if m ∣ n then ζ ^ (n / m) * poly S K β m n else 0 :=
      rotWeight_seq hS hL hM β d hζ ⟨n, Nat.pos_of_ne_zero z⟩
    have nd : ¬ m ∣ n := fun ⟨k, hk⟩ => hn ⟨k, hk.symm⟩
    rw [e, ite_eq_right nd, map_zero, zero_mul]
  have h1 := (inj.hasSum_iff out).2 h
  have h2 : (fun n => φ ((rotWeight hL hM β m ζ).seq n) * φ α ^ n) ∘ (fun n : ℕ => m * n) =
      fun n => if n = 0 then 0 else
        (∏ p : S with 0 < β p, (n.factorization p : Ω) ^ β p) * (φ ζ * φ α ^ m) ^ n :=
    funext fun n => term_eq hS φ hL hM β d hζ α n
  rw [h2] at h1
  exact h1.tsum_eq.symm

/-- The series `Φ_β` converges absolutely in the open unit disc. -/
theorem Phi_summable (hS : PrimeSet S) (φ : K →+* Ω) (β : S → ℕ) {z : Ω} (hz : ‖z‖ < 1) :
    Summable fun n : ℕ => ‖(if n = 0 then 0 else
      (∏ p : S with 0 < β p, (n.factorization p : Ω) ^ β p) * z ^ n : Ω)‖ := by
  have h := ValuePlace.weight_converges φ
    (rotWeight (S := S) (L := 1) (M := 1) one_pos one_pos β 1 1) z hz
  refine h.congr fun n => ?_
  have e := term_eq hS φ (L := 1) (M := 1) one_pos one_pos β (m := 1) dvd_rfl (ζ := 1)
    (one_pow 1) 1 n
  rw [I4Descenso.Specialization.term, PowerSeries.coeff_mk]
  have t : φ 1 * φ 1 ^ 1 = 1 := by rw [map_one, one_pow, one_mul]
  have u : φ 1 ^ n = 1 := by rw [map_one, one_pow]
  rw [one_mul n, t, u, mul_one (φ _)] at e
  rw [e]
  by_cases z0 : n = 0
  · rw [ite_eq_left z0, ite_eq_left z0, zero_mul]
  · rw [ite_eq_right z0, ite_eq_right z0, one_pow, mul_one]

end Values

/-! ### The rank -/

/-- The index of the printed family: `0 ≠ β ∈ E`, `m ∣ L`, `ζ^M = 1`, `ζ ∈ K`. -/
abbrev Entry (L M : ℕ) (E : Finset (S → ℕ)) : Type :=
  {β : S → ℕ // β ∈ E.filter fun β => β ≠ 0} × {m : ℕ // m ∈ L.divisors} ×
    {ζ : K // ζ ∈ Polynomial.nthRootsFinset M (1 : K)}

/-- Restriction of sequences to the positive indices, modulo periodic sequences. -/
def restrict : ((ℕ → K) ⧸ I6B.periods) →ₗ[K] ((ℕ+ → K) ⧸ perPos K) :=
  I6B.periods.mapQ (perPos K) (LinearMap.funLeft K K fun n : ℕ+ => (n : ℕ)) (by
    rintro u ⟨T, hT, h⟩
    exact ⟨T, hT, fun n m e => h n m n.pos m.pos e⟩)

theorem restrict_injective : Function.Injective restrict := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨u, rfl⟩ := Submodule.mkQ_surjective _ x
  rw [restrict, Submodule.mkQ_apply, Submodule.mapQ_apply, Submodule.Quotient.mk_eq_zero] at hx
  obtain ⟨T, hT, h⟩ := hx
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  exact ⟨T, hT, fun n m hn hm e => h ⟨n, hn⟩ ⟨m, hm⟩ e⟩

/-- The dimension of Theorem B for the printed family. -/
theorem rank_eq (hS : PrimeSet S) {L M : ℕ} (hL : 0 < L) (hM : 0 < M)
    (hLS : ∀ q, q.Prime → q ∣ L → q ∈ S) (E : Finset (S → ℕ))
    (down : ∀ β ∈ E, ∀ γ ≤ β, γ ∈ E) :
    Module.finrank K (Submodule.span K (Set.range fun i : Entry L M E =>
      I6B.periods.mkQ (rotWeight hL hM i.1.val i.2.1.val i.2.2.val).seq)) =
      rest S M * ∑ γ ∈ E with γ ≠ 0, ∏ p : S with γ p = 0, cellCount L M p := by
  obtain ⟨ζ, hζ⟩ := MovedPoints.exists_primitive hM
  rw [← finrank_rot hS hL.ne' hM.ne' hLS hζ E down]
  rw [(Submodule.equivMapOfInjective restrict restrict_injective _).finrank_eq, Submodule.map_span]
  have sets : restrict '' (Set.range fun i : Entry L M E =>
      I6B.periods.mkQ (rotWeight hL hM i.1.val i.2.1.val i.2.2.val).seq) =
      (perPos K).mkQ '' {f | ∃ β ∈ E, β ≠ 0 ∧ f ∈ rotSet S K L M β} := ?_
  · rw [sets]
  ext x
  constructor
  · rintro ⟨_, ⟨⟨⟨β, hβ⟩, ⟨m, hm⟩, ⟨ξ, hξ⟩⟩, rfl⟩, rfl⟩
    have d := (Nat.mem_divisors.1 hm).1
    have r := (Polynomial.mem_nthRootsFinset hM 1).1 hξ
    refine ⟨rot S K β m ξ, ⟨β, (mem_filter.1 hβ).1, (mem_filter.1 hβ).2, m, d, ξ, r, rfl⟩, ?_⟩
    change (perPos K).mkQ (rot S K β m ξ) =
      restrict (I6B.periods.mkQ (rotWeight hL hM β m ξ).seq)
    rw [restrict, Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.mapQ_apply]
    congr 1
    funext n
    exact (rotWeight_seq hS hL hM β d r n).symm
  · rintro ⟨_, ⟨β, hβ, β0, m, d, ξ, r, rfl⟩, rfl⟩
    refine ⟨_, ⟨⟨⟨β, mem_filter.2 ⟨hβ, β0⟩⟩, ⟨m, Nat.mem_divisors.2 ⟨d, hL.ne'⟩⟩,
      ⟨ξ, (Polynomial.mem_nthRootsFinset hM 1).2 r⟩⟩, rfl⟩, ?_⟩
    change restrict (I6B.periods.mkQ (rotWeight hL hM β m ξ).seq) =
      (perPos K).mkQ (rot S K β m ξ)
    rw [restrict, Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.mapQ_apply]
    congr 1
    funext n
    exact rotWeight_seq hS hL hM β d r n

/-- The printed formula from the first equality of Theorem B for the family of weights
`rotWeight`. -/
theorem trdeg_values {Ω : Type} [NormedField Ω] [Algebra K Ω] (hS : PrimeSet S) {L M : ℕ}
    (hL : 0 < L) (hM : 0 < M) (hLS : ∀ q, q.Prime → q ∣ L → q ∈ S) (E : Finset (S → ℕ))
    (down : ∀ β ∈ E, ∀ γ ≤ β, γ ∈ E) (α : K) (y : Entry L M E → Ω)
    (vals : ∀ i, HasSum (fun n => algebraMap K Ω
      ((rotWeight hL hM i.1.val i.2.1.val i.2.2.val).seq n) * algebraMap K Ω α ^ n) (y i))
    (rank : Algebra.trdeg K (IntermediateField.adjoin K (Set.range y)) =
      (Module.finrank K (Submodule.span K (Set.range fun i : Entry L M E =>
        I6B.periods.mkQ (rotWeight hL hM i.1.val i.2.1.val i.2.2.val).seq)) : Cardinal)) :
    Algebra.trdeg K (IntermediateField.adjoin K {y : Ω | ∃ β ∈ E, β ≠ 0 ∧ ∃ m, m ∣ L ∧
      ∃ ζ : Ω, ζ ^ M = 1 ∧ y = Phi Ω β (ζ * algebraMap K Ω α ^ m)}) =
      ((rest S M * ∑ γ ∈ E with γ ≠ 0, ∏ p : S with γ p = 0, cellCount L M p : ℕ) : Cardinal) := by
  rw [← rank_eq hS hL hM hLS E down, ← rank]
  have e : {y : Ω | ∃ β ∈ E, β ≠ 0 ∧ ∃ m, m ∣ L ∧
      ∃ ζ : Ω, ζ ^ M = 1 ∧ y = Phi Ω β (ζ * algebraMap K Ω α ^ m)} = Set.range y := by
    ext x
    constructor
    · rintro ⟨β, hβ, β0, m, d, ζ, hζ, rfl⟩
      obtain ⟨ξ, r, rfl⟩ := MovedPoints.root_mem_range (algebraMap K Ω) hM hζ
      let i : Entry L M E := ⟨⟨β, mem_filter.2 ⟨hβ, β0⟩⟩, ⟨m, Nat.mem_divisors.2 ⟨d, hL.ne'⟩⟩,
        ⟨ξ, (Polynomial.mem_nthRootsFinset hM 1).2 r⟩⟩
      exact ⟨i, value_eq hS (algebraMap K Ω) hL hM β d r α (vals i)⟩
    · rintro ⟨i, rfl⟩
      have d := (Nat.mem_divisors.1 i.2.1.property).1
      have r := (Polynomial.mem_nthRootsFinset hM 1).1 i.2.2.property
      refine ⟨i.1.val, (mem_filter.1 i.1.property).1, (mem_filter.1 i.1.property).2, i.2.1.val, d,
        algebraMap K Ω i.2.2.val, ?_, value_eq hS (algebraMap K Ω) hL hM _ d r α (vals i)⟩
      rw [← map_pow, r, map_one]
  rw [e]

end
end CandidateI.Weights
