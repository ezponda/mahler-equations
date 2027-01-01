import CandidateI.Thin.CompPrinted2
import CandidateI.Thin.CompDim

/-!
# Lemma 9.10 (`thincomp`) and Proposition 9.12 (`thinrank`), printed form, at one scale

Article I, `thin.tex`, Section "Rank after compression". The layer proves the lower bound for
`R_d` with the levels `Vlev` (products of at most `l` operators) and with one coordinate for each
element `m ≤ J H` of `𝒫`. Here the objects are the printed ones:

* `level l = V_l`, spanned by `z^j (y°)^ν ∏_i F_i^{μ_i}`, `j ∈ 𝓔`, `|ν| ≤ d`, `∑_i |μ_i| ≤ l d`;
* `Observed = 𝔆`, the packets of `𝒫` with minimum at most `J H`, and `obs = ob`;
* `columnRank = R_d`, the dimension of the span of the observations of `z^j (y°)^ν (f°)^μ`.

`Data` collects what the preceding lemmas give at a scale: the conclusion of Lemma 9.9, the
supports of the tails and the order bound of Theorem 5.1. `compression` is Lemma 9.10 and
`rank_first` the first inequality of Proposition 9.12. `Trace.RankList` derives `Data` from an
adapted list for every large `H`.
-/

set_option autoImplicit false

open Module PowerSeries CandidateI.Petridis
open CandidateI.Thin CandidateI.Thin.Comp

namespace CandidateI.Trace.Compression

variable {K : Type*} [Field K]

/-! ### The packets `𝔆` and the observations -/

/-- `𝔆`: the packets of `𝒫` with an element `≤ J₀` (printed `J₀ = J H`). -/
abbrev Observed (Pf : Finset ℕ) (G J0 : ℝ) : Type :=
  ↥(Finset.univ.image (pk Pf G J0))

/-- `ob(A) = (⟨A⟩_𝒞)_{𝒞 ∈ 𝔆}`, `⟨A⟩_𝒞 = ∑_{n ∈ 𝒞} [z^n]A · α^n`. -/
noncomputable def obs (Pf : Finset ℕ) (G J0 : ℝ) (α : K) :
    K⟦X⟧ →ₗ[K] (Observed Pf G J0 → K) :=
  ob (fun 𝒞 : Observed Pf G J0 => (𝒞 : Finset ℕ)) α

theorem packet_props (Pf : Finset ℕ) {G D J0 : ℝ} (hG : 0 ≤ G) (hDG : 2 * D ≤ G)
    (hpack : ∀ a ∈ Pf, ∀ b ∈ Pf, |(a : ℝ) - b| ≤ G → |(a : ℝ) - b| < D) :
    (∀ c : Observed Pf G J0, ∀ n ∈ (c : Finset ℕ), n ∈ Pf) ∧
    (∀ c : Observed Pf G J0, ∀ m ∈ (c : Finset ℕ), ∀ n ∈ (Pf : Set ℕ),
      |(n : ℝ) - m| ≤ G → n ∈ (c : Finset ℕ)) ∧
    (∀ c : Observed Pf G J0, ∀ m ∈ (c : Finset ℕ), ∀ n ∈ (c : Finset ℕ), |(n : ℝ) - m| < D) ∧
    (∀ c : Observed Pf G J0, ∃ m ∈ (c : Finset ℕ), (m : ℝ) ≤ J0) ∧
    (∀ n ∈ (Pf : Set ℕ), (n : ℝ) ≤ J0 → ∃ c : Observed Pf G J0, n ∈ (c : Finset ℕ)) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := pk_props Pf (J0 := J0) hG hDG hpack
  have lift : ∀ c : Observed Pf G J0, ∃ m, pk Pf G J0 m = (c : Finset ℕ) := fun c => by
    obtain ⟨m, -, e⟩ := Finset.mem_image.mp c.2
    exact ⟨m, e⟩
  refine ⟨fun c => ?_, fun c => ?_, fun c => ?_, fun c => ?_, fun n hn hJ => ?_⟩
  · obtain ⟨m, e⟩ := lift c
    rw [← e]
    exact h1 m
  · obtain ⟨m, e⟩ := lift c
    rw [← e]
    exact h2 m
  · obtain ⟨m, e⟩ := lift c
    rw [← e]
    exact h3 m
  · obtain ⟨m, e⟩ := lift c
    rw [← e]
    exact h4 m
  · obtain ⟨m, hm⟩ := h5 n hn hJ
    exact ⟨⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ m)⟩, hm⟩

/-! ### The levels `V_l` -/

/-- `∏_i F_i^{μ_i}`. -/
noncomputable def rotProd {k r : ℕ} (F : Fin k → Fin r → K⟦X⟧) (μ : Fin k → Fin r → ℕ) : K⟦X⟧ :=
  ∏ i, ∏ ρ, F i ρ ^ μ i ρ

/-- `V_l`: the span of `z^j (y°)^ν ∏_i F_i^{μ_i}` with `j ∈ 𝓔`, `|ν| ≤ d`, `∑_i |μ_i| ≤ l d`.
An exponent `ν ∈ ℕ^s` with `|ν| ≤ d` is an element of `Sym (Option (Fin s)) d`. -/
noncomputable def level {s r k : ℕ} (d : ℕ) (Ef : Finset ℕ) (y : Fin s → K⟦X⟧)
    (F : Fin k → Fin r → K⟦X⟧) (l : ℕ) : Submodule K K⟦X⟧ :=
  Submodule.span K {x | ∃ j ∈ Ef, ∃ ν : Sym (Option (Fin s)) d, ∃ μ : Fin k → Fin r → ℕ,
    ∑ i, ∑ ρ, μ i ρ ≤ l * d ∧ x = X ^ j * ynu y ν * rotProd F μ}

theorem rotProd_add_single {k r d : ℕ} (F : Fin k → Fin r → K⟦X⟧) (μ : Fin k → Fin r → ℕ)
    (o : Fin k × Expo r d) :
    rotProd F (fun i ρ => μ i ρ + if i = o.1 then (o.2.1 ρ : ℕ) else 0) =
      Fop F o * rotProd F μ := by
  have h : ∏ i, ∏ ρ, F i ρ ^ (if i = o.1 then (o.2.1 ρ : ℕ) else 0) = Fop F o := by
    rw [Finset.prod_eq_single o.1]
    · unfold Fop
      exact Finset.prod_congr rfl fun ρ _ => by rw [ite_eq_left rfl]
    · intro i _ hi
      exact Finset.prod_eq_one fun ρ _ => by rw [ite_eq_right hi, pow_zero]
    · intro h
      exact absurd (Finset.mem_univ _) h
  unfold rotProd
  simp only [pow_add, Finset.prod_mul_distrib]
  rw [h, mul_comm]

theorem sum_add_single {k r d : ℕ} (μ : Fin k → Fin r → ℕ) (o : Fin k × Expo r d) :
    ∑ i, ∑ ρ, (μ i ρ + if i = o.1 then (o.2.1 ρ : ℕ) else 0) =
      (∑ i, ∑ ρ, μ i ρ) + ∑ ρ, (o.2.1 ρ : ℕ) := by
  simp only [Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single o.1]
  · exact Finset.sum_congr rfl fun ρ _ => by rw [ite_eq_left rfl]
  · intro i _ hi
    exact Finset.sum_eq_zero fun ρ _ => by rw [ite_eq_right hi]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- `F_i^μ V_l ⊂ V_{l+1}` for `|μ| ≤ d`. -/
theorem level_mul {s r k d : ℕ} (Ef : Finset ℕ) (y : Fin s → K⟦X⟧) (F : Fin k → Fin r → K⟦X⟧)
    (o : Fin k × Expo r d) (l : ℕ) {A : K⟦X⟧} (hA : A ∈ level d Ef y F l) :
    Fop F o * A ∈ level d Ef y F (l + 1) := by
  unfold level at hA ⊢
  induction hA using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j, hj, ν, μ, hμ, rfl⟩ := hx
    refine Submodule.subset_span ⟨j, hj, ν,
      fun i ρ => μ i ρ + if i = o.1 then (o.2.1 ρ : ℕ) else 0, ?_, ?_⟩
    · rw [sum_add_single, Nat.add_mul, one_mul]
      exact Nat.add_le_add hμ o.2.2
    · rw [rotProd_add_single]
      ring
  | zero =>
    rw [mul_zero]
    exact Submodule.zero_mem _
  | add x z _ _ hx hz =>
    rw [mul_add]
    exact Submodule.add_mem _ hx hz
  | smul c x _ hx =>
    rw [mul_smul_comm]
    exact Submodule.smul_mem _ c hx

/-- Through degree `2JH` the series of `V_l` have their coefficients on `𝓔 + 𝒯_{(l+1)d}`. -/
theorem level_supp {s r k d R : ℕ} {A : Set ℕ} (Ef : Finset ℕ) (y : Fin s → K⟦X⟧)
    (F : Fin k → Fin r → K⟦X⟧) (hy : ∀ σ, SuppOn R A (y σ)) (hF : ∀ i ρ, SuppOn R A (F i ρ))
    (l : ℕ) {B : K⟦X⟧} (hB : B ∈ level d Ef y F l) :
    SuppOn R {m | ∃ j ∈ Ef, ∃ n ∈ Sums A ((l + 1) * d), m = j + n} B := by
  rw [← mem_suppSub]
  refine (Submodule.span_le.mpr ?_) hB
  rintro _ ⟨j, hj, ν, μ, hμ, rfl⟩
  have hw : SuppOn R (Sums A (l * d)) (rotProd F μ) := by
    have h1 := suppOn_prod (R := R) (A := A) (Finset.univ : Finset (Fin k × Fin r))
      (fun p => F p.1 p.2) (fun p => hF p.1 p.2) (fun p => μ p.1 p.2)
    rw [Fintype.prod_prod_type, Fintype.sum_prod_type] at h1
    exact suppOn_mono (sums_mono_len hμ) h1
  have h1 := suppOn_mul (suppOn_mul (suppOn_X_pow (K := K) R j) (suppOn_ynu y hy ν)) hw
  refine suppOn_mono ?_ h1
  rintro _ ⟨_, ⟨j', hj', n1, hn1, rfl⟩, n2, hn2, rfl⟩
  have hjj : j' = j := hj'
  refine ⟨j', hjj ▸ hj, n1 + n2, ?_, by ring⟩
  refine sums_mono_len (le_of_eq ?_) (sums_add hn1 hn2)
  rw [Nat.add_mul, one_mul, Nat.add_comm]

/-- `V_0` is spanned by the series `z^j (y°)^ν`. -/
theorem level_zero {s r k d : ℕ} (Ef : Finset ℕ) (y : Fin s → K⟦X⟧) (F : Fin k → Fin r → K⟦X⟧) :
    level d Ef y F 0 = Submodule.span K (Set.range
      fun a : ↥Ef × Sym (Option (Fin s)) d => X ^ (a.1 : ℕ) * ynu y a.2) := by
  unfold level
  congr 1
  ext x
  constructor
  · rintro ⟨j, hj, ν, μ, hμ, rfl⟩
    have z : ∀ i ρ, μ i ρ = 0 := by
      intro i ρ
      have h1 : μ i ρ ≤ ∑ ρ, μ i ρ :=
        Finset.single_le_sum (f := fun ρ => μ i ρ) (fun _ _ => Nat.zero_le _) (Finset.mem_univ ρ)
      have h2 : ∑ ρ, μ i ρ ≤ ∑ i, ∑ ρ, μ i ρ :=
        Finset.single_le_sum (f := fun i => ∑ ρ, μ i ρ) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ i)
      omega
    refine ⟨(⟨j, hj⟩, ν), ?_⟩
    have one : rotProd F μ = 1 := by
      unfold rotProd
      exact Finset.prod_eq_one fun i _ => Finset.prod_eq_one fun ρ _ => by rw [z i ρ, pow_zero]
    simp only [one, mul_one]
  · rintro ⟨a, rfl⟩
    refine ⟨a.1, a.1.2, a.2, fun _ _ => 0, by simp, ?_⟩
    simp [rotProd]

/-! ### The data of a scale -/

/-- `R_d`: the dimension of the span of the observations of the columns
`z^j (y°)^ν (f°)^μ`, `j ∈ 𝓔`, `|ν| ≤ d`, `|μ| ≤ d`. -/
noncomputable def columnRank {s r : ℕ} (d : ℕ) (Pf Ef : Finset ℕ) (G J0 : ℝ) (α : K)
    (y : Fin s → K⟦X⟧) (fo : Fin r → K⟦X⟧) : ℕ :=
  finrank K (Submodule.span K (Set.range
    fun p : (↥Ef × Sym (Option (Fin s)) d) × Expo r d =>
      obs Pf G J0 α (X ^ (p.1.1 : ℕ) * (ynu y p.1.2 * fmu fo p.2))))

/-- The packet conditions on `𝒫`, from the conditions on the sums `j + n < R`. -/
theorem packets_below {Ef : Finset ℕ} {A Cl : Set ℕ} (hCl : Cl ⊆ A) {L R q : ℕ} {G D : ℝ}
    (h : ∀ j ∈ Ef, ∀ j' ∈ Ef, ∀ n ∈ Sums A L, ∀ n' ∈ Sums A L, j + n < R → j' + n' < R →
      |((j + n : ℕ) : ℝ) - ((j' + n' : ℕ) : ℝ)| ≤ G →
        |((j + n : ℕ) : ℝ) - ((j' + n' : ℕ) : ℝ)| < D ∧ (q : ℤ) ∣ (n : ℤ) - n' ∧
          (n ∈ Sums Cl L → n' ∈ Sums Cl L → j + n = j' + n')) :
    (∀ a ∈ pfSet Ef A L R, ∀ b ∈ pfSet Ef A L R, |(a : ℝ) - b| ≤ G → |(a : ℝ) - b| < D) ∧
    (∀ a ∈ pfSet Ef A L R, ∀ b ∈ pfSet Ef A L R,
      a ∈ {m | ∃ j ∈ Ef, ∃ n ∈ Sums Cl L, m = j + n} →
      b ∈ {m | ∃ j ∈ Ef, ∃ n ∈ Sums Cl L, m = j + n} → |(a : ℝ) - b| ≤ G → a = b) := by
  refine ⟨fun a ha b hb hab => ?_, fun a ha b hb haC hbC hab => ?_⟩
  · obtain ⟨la, j, hj, n, hn, rfl⟩ := mem_pfSet.mp ha
    obtain ⟨lb, j', hj', n', hn', rfl⟩ := mem_pfSet.mp hb
    exact (h j hj j' hj' n hn n' hn' la lb hab).1
  · have la := (mem_pfSet.mp ha).1
    have lb := (mem_pfSet.mp hb).1
    obtain ⟨j, hj, n, hn, rfl⟩ := haC
    obtain ⟨j', hj', n', hn', rfl⟩ := hbC
    exact (h j hj j' hj' n (sums_mono hCl hn) n' (sums_mono hCl hn') la lb hab).2.2 hn hn'

/-- What the lemmas before Lemma 9.10 give at one scale. `y = y°`, `fo = f°` are the tails,
`ζ_1, …, ζ_k` (`k = k' + 1`) the rotations, `A = 𝒩`, `Cl = 𝒩^cl`, `R` the bound of the indices
(printed `2JH`), `J0 = JH`, `D = ηG/50`, `L = (k + 1) d`. -/
structure Data {s r k' : ℕ} (d q : ℕ) (y : Fin s → K⟦X⟧) (fo : Fin r → K⟦X⟧)
    (ζ : Fin (k' + 1) → K) (Ef : Finset ℕ) (A Cl : Set ℕ) (R : ℕ) (G D J0 : ℝ) : Prop where
  q_pos : 0 < q
  /-- The rotations have order dividing `q`. -/
  root : ∀ i, ζ i ^ q = 1
  clean : Cl ⊆ A
  G_nonneg : 0 ≤ G
  D_le : 2 * D ≤ G
  range : J0 + 2 * D ≤ R
  J0_lt : J0 < R
  /-- The conclusion of Lemma 9.9 for the set `𝓔`, on the elements of `𝒫`, that is, below `R`. -/
  packets : ∀ j ∈ Ef, ∀ j' ∈ Ef, ∀ n ∈ Sums A ((k' + 2) * d), ∀ n' ∈ Sums A ((k' + 2) * d),
    j + n < R → j' + n' < R → |((j + n : ℕ) : ℝ) - ((j' + n' : ℕ) : ℝ)| ≤ G →
      |((j + n : ℕ) : ℝ) - ((j' + n' : ℕ) : ℝ)| < D ∧ (q : ℤ) ∣ (n : ℤ) - n' ∧
        (n ∈ Sums Cl ((k' + 2) * d) → n' ∈ Sums Cl ((k' + 2) * d) → j + n = j' + n')
  /-- The members of `𝒩` are at least `B ≥ ηG/50`. -/
  large : ∀ a ∈ A, D ≤ a
  y_supp : ∀ σ, SuppOn R A (y σ)
  f_supp : ∀ ρ, SuppOn R A (fo ρ)
  /-- `y°` is invariant under the rotations. -/
  y_dvd : ∀ σ n, PowerSeries.coeff n (y σ) ≠ 0 → q ∣ n
  y_clean : ∀ σ, SuppOn R Cl (y σ)
  f_clean : ∀ p : Fin (k' + 1) × Fin r,
    SuppOn R Cl (rescale (ζ p.1) (fo p.2) - rescale (ζ ⟨0, Nat.succ_pos k'⟩) (fo p.2))
  /-- The bound of Theorem 5.1 for the combinations of `z^j (y°)^ν`. -/
  order_zero : ∀ c : ↥Ef × Sym (Option (Fin s)) d → K, c ≠ 0 → ∃ w : ℕ, (w : ℝ) ≤ J0 ∧
    PowerSeries.coeff w (∑ a, c a • (X ^ (a.1 : ℕ) * ynu y a.2)) ≠ 0
  /-- The bound of Theorem 5.1 for the combinations of
  `z^j (y°)^ν ∏_{i ≥ 2} (F_i - F_1)^{λ_i}`, `∑ |λ_i| ≤ d`. -/
  order : ∀ c : (↥Ef × Sym (Option (Fin s)) d) × Sym (Option (Fin k' × Fin r)) d → K, c ≠ 0 →
    ∃ w : ℕ, (w : ℝ) ≤ J0 ∧ PowerSeries.coeff w (∑ m, c m • ((X ^ (m.1.1 : ℕ) * ynu y m.1.2) *
      Dlam (fun i ρ => rescale (ζ i) (fo ρ)) m.2)) ≠ 0

section Scale
variable {s r k' d q R : ℕ} {y : Fin s → K⟦X⟧} {fo : Fin r → K⟦X⟧} {ζ : Fin (k' + 1) → K}
  {Ef : Finset ℕ} {A Cl : Set ℕ} {G D J0 : ℝ}

/-- `F_i = f°(ζ_i z)`. -/
noncomputable def rotated (ζ : Fin (k' + 1) → K) (fo : Fin r → K⟦X⟧) :
    Fin (k' + 1) → Fin r → K⟦X⟧ := fun i ρ => rescale (ζ i) (fo ρ)

/-- `X_l = ob(V_l)`, for the packets of `𝒫 = (𝓔 + 𝒯_L) ∩ [0, R)`, `L = (k + 1) d`. -/
noncomputable def image (d : ℕ) (y : Fin s → K⟦X⟧) (fo : Fin r → K⟦X⟧) (ζ : Fin (k' + 1) → K)
    (Ef : Finset ℕ) (A : Set ℕ) (R : ℕ) (G J0 : ℝ) (α : K) (l : ℕ) :
    Submodule K (Observed (pfSet Ef A ((k' + 2) * d) R) G J0 → K) :=
  (level d Ef y (rotated ζ fo) l).map (obs (pfSet Ef A ((k' + 2) * d) R) G J0 α)

/-- **The assertions of Lemma 9.10 (`thincomp`)**, for `k = k' + 1` rotations and `s = t - r`:
(i) there are endomorphisms `T̃_{i,μ}` of `K^𝔆`, `1 ≤ i ≤ k`, `|μ| ≤ d`, independent of the level,
with `F_i^μ V_l ⊂ V_{l+1}` and `ob(F_i^μ A) = T̃_{i,μ} ob(A)` for `A ∈ V_l`, `l < k`; the induced
maps `X_l → X_{l+1}`, zero on `X_k`, are pairwise commuting endomorphisms of
`𝒲 = X_0 ⊕ ⋯ ⊕ X_k` (`gradedOp`);
(ii) `dim 𝒪X_0 ≤ k R_d`;
(iii) `dim X_0 = |𝓔| C(t - r + d, d)`, and `dim 𝒪^k W ≥ dim W · C((k - 1) r + d, d)` for every
subspace `W ⊂ X_0`.
In (ii) and (iii) `X_0` is the summand of index `0` of `𝒲` (`X0copy`). -/
def CompressedMultiplication (d : ℕ) (y : Fin s → K⟦X⟧) (fo : Fin r → K⟦X⟧) (ζ : Fin (k' + 1) → K)
    (Ef : Finset ℕ) (A : Set ℕ) (R : ℕ) (G J0 : ℝ) (α : K) : Prop :=
    ∃ (T : Fin (k' + 1) × Expo r d →
          Module.End K (Observed (pfSet Ef A ((k' + 2) * d) R) G J0 → K))
      (maps : ∀ o, ∀ l < k' + 1, ∀ x ∈ image d y fo ζ Ef A R G J0 α l,
          T o x ∈ image d y fo ζ Ef A R G J0 α (l + 1)),
      (∀ o, ∀ l < k' + 1, ∀ B ∈ level d Ef y (rotated ζ fo) l,
        Fop (rotated ζ fo) o * B ∈ level d Ef y (rotated ζ fo) (l + 1) ∧
        obs (pfSet Ef A ((k' + 2) * d) R) G J0 α (Fop (rotated ζ fo) o * B) =
          T o (obs (pfSet Ef A ((k' + 2) * d) R) G J0 α B)) ∧
      (∀ o o', Commute (gradedOp (image d y fo ζ Ef A R G J0 α) (k' + 1) (T o) (maps o))
        (gradedOp (image d y fo ζ Ef A R G J0 α) (k' + 1) (T o') (maps o'))) ∧
      finrank K (act (fun o => gradedOp (image d y fo ζ Ef A R G J0 α) (k' + 1) (T o) (maps o))
          (X0copy (image d y fo ζ Ef A R G J0 α) (k' + 1))) ≤
        (k' + 1) * columnRank d (pfSet Ef A ((k' + 2) * d) R) Ef G J0 α y fo ∧
      finrank K (image d y fo ζ Ef A R G J0 α 0) = Ef.card * (s + d).choose d ∧
      ∀ W ≤ X0copy (image d y fo ζ Ef A R G J0 α) (k' + 1),
        finrank K W * (k' * r + d).choose d ≤
          finrank K ((act fun o =>
            gradedOp (image d y fo ζ Ef A R G J0 α) (k' + 1) (T o) (maps o))^[k' + 1] W)

/-- **Lemma 9.10 (`thincomp`)** at one scale. Uses: none. -/
theorem compression (h : Data d q y fo ζ Ef A Cl R G D J0) {α : K} (hα : α ≠ 0) :
    CompressedMultiplication d y fo ζ Ef A R G J0 α := by
  unfold CompressedMultiplication
  classical
  obtain ⟨hq0, hζ, hCl, hG, hDG, hrange, hJR, hpw, hAD, hy, hf, hyq, hyc, hdc, hord0, hord⟩ := h
  set L := (k' + 2) * d with hL
  set Pf := pfSet Ef A L R with hPf
  set Fent : Fin (k' + 1) → Fin r → K⟦X⟧ := rotated ζ fo with hFent
  obtain ⟨hpack, hiii⟩ := packets_below hCl hpw
  have hPfR : ∀ n ∈ Pf, n < R := fun n hn => (mem_pfSet.mp hn).1
  obtain ⟨hsub, hclose, hdiam, hmin, hcover⟩ := packet_props Pf (J0 := J0) hG hDG hpack
  have hDleG : D ≤ G := by
    rcases le_or_gt 0 D with h | h <;> linarith
  have hCR : ∀ c : Observed Pf G J0, ∀ n ∈ (c : Finset ℕ), n < R := fun c n hn =>
    hPfR n (hsub c n hn)
  have hFe : ∀ i ρ, SuppOn R A (Fent i ρ) := fun i ρ => suppOn_rescale _ (hf ρ)
  have hFo : ∀ o : Fin (k' + 1) × Expo r d, SuppOn R (Sums A d) (Fop Fent o) := fun o =>
    suppOn_mono (sums_mono_len o.2.2) (suppOn_prod Finset.univ (Fent o.1) (hFe o.1) _)
  have hLl : ∀ l < k' + 1, (l + 1) * d + d ≤ L := by
    intro l hl
    have := Nat.mul_le_mul_right d (show l + 2 ≤ k' + 2 by omega)
    calc (l + 1) * d + d = (l + 2) * d := by ring
      _ ≤ L := this
  -- (i)
  have hcl := fun (o : Fin (k' + 1) × Expo r d) l (hl : l < k' + 1) =>
    claim_classes (fun c : Observed Pf G J0 => (c : Finset ℕ)) (Pf : Set ℕ) hDleG hclose hdiam
      hmin hcover hrange (Sums A d) {m | ∃ j ∈ Ef, ∃ n ∈ Sums A ((l + 1) * d), m = j + n}
      {m | ∃ j ∈ Ef, ∃ n ∈ Sums A L, m = j + n} (fun e he => sums_zero_or_ge hAD he)
      (by
        rintro e he _ ⟨j, hj, n, hn, rfl⟩
        exact ⟨j, hj, e + n, sums_mono_len (by have := hLl l hl; omega) (sums_add he hn),
          by ring⟩)
      (fun m hm hmR => mem_pfSet.mpr ⟨hmR, hm⟩)
      (by
        rintro m ⟨j, hj, n, hn, rfl⟩ hmR
        exact mem_pfSet.mpr ⟨hmR, j, hj, n, sums_mono_len (by have := hLl l hl; omega) hn, rfl⟩)
  have hmul : ∀ o, ∀ l < k' + 1, ∀ B ∈ level d Ef y Fent l,
      Fop Fent o * B ∈ level d Ef y Fent (l + 1) := fun o l _ B hB => level_mul Ef y Fent o l hB
  have hob := (thincomp_i (fun c : Observed Pf G J0 => (c : Finset ℕ)) α hCR
    (level d Ef y Fent) (fun l => {m | ∃ j ∈ Ef, ∃ n ∈ Sums A ((l + 1) * d), m = j + n})
    (Fop Fent) (fun _ => Sums A d)
    (fun _ => tauP (fun c : Observed Pf G J0 => (c : Finset ℕ)) (Pf : Set ℕ)) (fun o => hFo o)
    (fun l _ B hB => level_supp Ef y Fent hy hFe l hB) (fun o l hl => (hcl o l hl).1)
    (fun o l hl => (hcl o l hl).2) hmul).1
  let T : Fin (k' + 1) × Expo r d → Module.End K (Observed Pf G J0 → K) := fun o =>
    Tmap α (Fop Fent o) R (tauP (fun c : Observed Pf G J0 => (c : Finset ℕ)) (Pf : Set ℕ))
  have maps := levels_maps (obs Pf G J0 α) (level d Ef y Fent) (k' + 1) (Fop Fent) T hob hmul
  have comm := levels_comm (obs Pf G J0 α) (level d Ef y Fent) (k' + 1) (Fop Fent) T hob hmul
  -- the clean supports
  have hcl0 : ∀ a : ↥Ef × Sym (Option (Fin s)) d,
      SuppOn R {m | ∃ j ∈ Ef, ∃ n ∈ Sums Cl L, m = j + n} (X ^ (a.1 : ℕ) * ynu y a.2) := by
    intro a
    refine suppOn_mono ?_ (suppOn_mul (suppOn_X_pow (K := K) R (a.1 : ℕ)) (suppOn_ynu y hyc a.2))
    rintro _ ⟨j', hj', n, hn, rfl⟩
    have hjj : j' = (a.1 : ℕ) := hj'
    exact ⟨j', hjj ▸ a.1.2, n, sums_mono_len (by have := hLl 0 (Nat.succ_pos k'); omega) hn, rfl⟩
  have hcl1 : ∀ m : (↥Ef × Sym (Option (Fin s)) d) × Sym (Option (Fin k' × Fin r)) d,
      SuppOn R {m | ∃ j ∈ Ef, ∃ n ∈ Sums Cl L, m = j + n}
        ((X ^ (m.1.1 : ℕ) * ynu y m.1.2) * Dlam Fent m.2) := by
    intro m
    have hDl : SuppOn R (Sums Cl d) (Dlam Fent m.2) :=
      suppOn_mono (sums_mono_len (diffSet_card_le m.2))
        (suppOn_mprod (fun p : Fin (k' + 1) × Fin r => Fent p.1 p.2 - Fent ⟨0, Nat.succ_pos k'⟩ p.2)
          hdc (diffSet m.2))
    refine suppOn_mono ?_ (suppOn_mul (suppOn_mul (suppOn_X_pow (K := K) R (m.1.1 : ℕ))
      (suppOn_ynu y hyc m.1.2)) hDl)
    rintro _ ⟨_, ⟨j', hj', n1, hn1, rfl⟩, n2, hn2, rfl⟩
    have hjj : j' = (m.1.1 : ℕ) := hj'
    exact ⟨j', hjj ▸ m.1.1.2, n1 + n2,
      sums_mono_len (by have := hLl 0 (Nat.succ_pos k'); omega) (sums_add hn1 hn2), by ring⟩
  have hQcl : ∀ n ∈ {m | ∃ j ∈ Ef, ∃ n ∈ Sums Cl L, m = j + n}, n < R → n ∈ (Pf : Set ℕ) := by
    rintro m ⟨j, hj, n, hn, rfl⟩ hmR
    exact mem_pfSet.mpr ⟨hmR, j, hj, n, sums_mono hCl hn, rfl⟩
  have hdist : ∀ c : Observed Pf G J0, ∀ a ∈ (c : Finset ℕ), ∀ b ∈ (c : Finset ℕ),
      a ∈ {m | ∃ j ∈ Ef, ∃ n ∈ Sums Cl L, m = j + n} →
      b ∈ {m | ∃ j ∈ Ef, ∃ n ∈ Sums Cl L, m = j + n} → a = b := fun c a ha b hb haQ hbQ =>
    hiii a (hsub c a ha) b (hsub c b hb) haQ hbQ ((hdiam c b hb a ha).le.trans hDleG)
  have hV0 := level_zero (d := d) Ef y Fent
  refine ⟨T, maps, fun o l hl B hB => ⟨hmul o l hl B hB, hob o l hl B hB⟩,
    fun o o' => graded_commute _ (k' + 1) _ _ (maps o) (maps o') (comm o o'), ?_, ?_, ?_⟩
  · -- (ii)
    have hZ : ∀ (o : Fin (k' + 1) × Expo r d) (b : ↥Ef × Sym (Option (Fin s)) d),
        SuppOn R (Sums A L) (ynu y b.2 * fmu fo o.2) := by
      intro o b
      refine suppOn_mono ?_ (suppOn_mul (suppOn_ynu y hy b.2) (suppOn_fmu fo hf o.2))
      rintro _ ⟨x, hx, z, hz, rfl⟩
      exact sums_mono_len (by have := hLl 0 (Nat.succ_pos k'); omega) (sums_add hx hz)
    have hii := thincomp_ii (fun c : Observed Pf G J0 => (c : Finset ℕ)) α
      (fun a : ↥Ef × Sym (Option (Fin s)) d => (a.1 : ℕ)) (fun a => ynu y a.2)
      (fun o : Fin (k' + 1) × Expo r d => fmu fo o.2) (fun o => o.1) ζ
      (fun i => rho (Rep (fun c : Observed Pf G J0 => (c : Finset ℕ)) Ef A L) (ζ i)) T
      (Submodule.span K (Set.range
        fun p : (↥Ef × Sym (Option (Fin s)) d) × Expo r d =>
          obs Pf G J0 α (X ^ (p.1.1 : ℕ) * (ynu y p.1.2 * fmu fo p.2))))
      (fun i' a => rescale_ynu y (hζ i') hyq a.2)
      (fun o a => by
        rw [← Fop_eq_rescale fo ζ o]
        refine hob o 0 (Nat.succ_pos k') _ ?_
        rw [hV0]
        exact Submodule.subset_span ⟨a, rfl⟩)
      (fun o a => Submodule.subset_span ⟨(a, o.2), rfl⟩)
      (by
        intro o a c n hn hcoef
        have hjn : (a.1 : ℕ) ≤ n := by
          by_contra hjn
          apply hcoef
          rw [coeff_X_pow_mul', ite_eq_right hjn]
        have hcoef' := hcoef
        rw [coeff_X_pow_mul', ite_eq_left hjn] at hcoef'
        have hmS := hZ o a (n - (a.1 : ℕ)) (by have := hCR c n hn; omega) hcoef'
        refine rho_spec (Rep (fun c : Observed Pf G J0 => (c : Finset ℕ)) Ef A L) (hζ o.1) hq0 ?_
          ⟨(a.1 : ℕ), a.1.2, by rwa [Nat.add_sub_cancel' hjn], hmS⟩
        rintro c m m' ⟨i1, hi1, hm, hmA⟩ ⟨i2, hi2, hm', hmA'⟩
        exact (hpw i1 hi1 i2 hi2 m hmA m' hmA' (hCR c _ hm) (hCR c _ hm')
          ((hdiam c (i2 + m') hm' (i1 + m) hm).le.trans hDleG)).2.1)
    rw [← hV0] at hii
    exact (act_X0copy_le _ (k' + 1) (Nat.succ_pos k') T maps).trans hii
  · -- (iii), the dimension of `X_0`
    have h0 := dim_X0 (fun c : Observed Pf G J0 => (c : Finset ℕ)) hα (Pf : Set ℕ) hJR hCR hcover
      (fun a : ↥Ef × Sym (Option (Fin s)) d => X ^ (a.1 : ℕ) * ynu y a.2) hord0 _ hcl0 hQcl hdist
    rw [← hV0, Fintype.card_prod, Fintype.card_coe, card_sym_option] at h0
    exact h0
  · -- (iii), the growth
    intro W hW
    have h1 := thincomp_iii_abstract (fun c : Observed Pf G J0 => (c : Finset ℕ)) hα
      (level d Ef y Fent) (k' + 1) (Fop Fent) T hob hmul maps
      (fun a : ↥Ef × Sym (Option (Fin s)) d => X ^ (a.1 : ℕ) * ynu y a.2) hV0 (Dlam Fent)
      (fun lm => Dlam_mem_words Fent lm) (Pf : Set ℕ) hJR hCR hcover hord _ hcl1 hQcl hdist W hW
    have hΛ : Fintype.card (Sym (Option (Fin k' × Fin r)) d) = (k' * r + d).choose d := by
      rw [Sym.card_sym_eq_choose, Fintype.card_option, Fintype.card_prod, Fintype.card_fin,
        Fintype.card_fin]
      congr 1
      omega
    rw [hΛ] at h1
    exact h1

/-- **Proposition 9.12 (`thinrank`), first inequality**, at one scale, in the form
`|𝓔| C(t - r + d, d) C((k - 1) r + d, d)^{1/k} ≤ k R_d`, with `k = k' + 1`, `s = t - r`.
From Lemma 9.10 and Lemma 9.11 (`Petridis.lower_bound`). Uses: none. -/
theorem rank_first (h : Data d q y fo ζ Ef A Cl R G D J0) {α : K} (hα : α ≠ 0) :
    ((Ef.card * (s + d).choose d : ℕ) : ℝ) *
        ((k' * r + d).choose d : ℝ) ^ (1 / ((k' + 1 : ℕ) : ℝ)) ≤
      (((k' + 1) * columnRank d (pfSet Ef A ((k' + 2) * d) R) Ef G J0 α y fo : ℕ) : ℝ) := by
  obtain ⟨T, maps, -, comm, two, dim, three⟩ := compression h hα
  rcases Nat.eq_zero_or_pos Ef.card with z | pos
  · rw [z, Nat.zero_mul, Nat.cast_zero, zero_mul]
    exact Nat.cast_nonneg _
  · refine rank_after_compression _ comm _ (Nat.succ_pos k')
      (Nat.mul_pos pos (Nat.choose_pos (Nat.le_add_left d s))) ?_ two three
    rw [finrank_X0copy]
    exact dim

/-- **Proposition 9.12 (`thinrank`)**, both inequalities, at one scale: if `|𝓔| ≥ c₀ H/G` then
`R_d ≥ (1/k) |𝓔| C(t - r + d, d) C((k - 1) r + d, d)^{1/k} ≥ c₁ (H/G) d^{t - r/k}`, `t = s + r`,
`c₁ = c₀/(k (t - r)! ((k - 1) r)!^{1/k})`. Uses: none. -/
theorem rank_both (h : Data d q y fo ζ Ef A Cl R G D J0) {α : K} (hα : α ≠ 0) (hd : 0 < d)
    {c₀ H G' : ℝ} (hc₀ : 0 ≤ c₀) (hH : 0 ≤ H) (hG' : 0 < G') (hE : c₀ * H / G' ≤ Ef.card) :
    c₀ / ((k' + 1 : ℕ) * s.factorial * ((k' * r).factorial : ℝ) ^ (1 / ((k' + 1 : ℕ) : ℝ))) *
        (H / G') * (d : ℝ) ^ (((s + r : ℕ) : ℝ) - r / ((k' + 1 : ℕ) : ℝ)) ≤
      1 / ((k' + 1 : ℕ) : ℝ) * Ef.card * ((s + d).choose d : ℝ) *
        ((k' * r + d).choose d : ℝ) ^ (1 / ((k' + 1 : ℕ) : ℝ)) ∧
    1 / ((k' + 1 : ℕ) : ℝ) * Ef.card * ((s + d).choose d : ℝ) *
        ((k' * r + d).choose d : ℝ) ^ (1 / ((k' + 1 : ℕ) : ℝ)) ≤
      (columnRank d (pfSet Ef A ((k' + 2) * d) R) Ef G J0 α y fo : ℝ) := by
  have hk : (0 : ℝ) < ((k' + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k'
  constructor
  · have h2 := rank_explicit (k := k' + 1) (a := s) (b := k' * r) (Nat.succ_pos k') hd hc₀ hH hG' hE
    have e : (s : ℝ) + ((k' * r : ℕ) : ℝ) / ((k' + 1 : ℕ) : ℝ) =
        ((s + r : ℕ) : ℝ) - r / ((k' + 1 : ℕ) : ℝ) := by
      rw [eq_sub_iff_add_eq, add_assoc, ← add_div]
      push_cast at hk ⊢
      rw [show (k' : ℝ) * r + r = (k' + 1) * r by ring, mul_div_cancel_left₀ _ hk.ne']
    rw [e] at h2
    exact h2
  · have h1 := rank_first h hα
    rw [Nat.cast_mul, Nat.cast_mul (k' + 1)] at h1
    have e : 1 / ((k' + 1 : ℕ) : ℝ) * Ef.card * ((s + d).choose d : ℝ) *
        ((k' * r + d).choose d : ℝ) ^ (1 / ((k' + 1 : ℕ) : ℝ)) =
        (Ef.card * ((s + d).choose d : ℝ) *
          ((k' * r + d).choose d : ℝ) ^ (1 / ((k' + 1 : ℕ) : ℝ))) / ((k' + 1 : ℕ) : ℝ) := by
      ring
    rw [e, div_le_iff₀ hk, mul_comm (columnRank d _ Ef G J0 α y fo : ℝ)]
    exact h1

end Scale

end CandidateI.Trace.Compression
