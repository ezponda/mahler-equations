import CandidateII.Mixed.VarChart

/-!
# The contact estimate for the joint tuple (Lemma `mixed:transport`, paragraph *Contact*)

`joint_uniform_contact`: for every finite set of block tags, every derivative order `J` and every
list of weight operators, the joint family of the variable observations and of the series
`W_{[i]}(x^n)`, `q ∤ n`, satisfies the uniform contact estimate of Corollary `norm:return`: a nonzero
polynomial over `K` of total degree at most `D` in `x` and finitely many distinct members with labels
at most `M` has order `v` with `log(2+v)` at most a fixed polynomial in the number of distinct labels,
`log M` and `log D`.

There is no hypothesis on the joint tuple: the finite system comes from `Chart.sum`, the nonvanishing
from Lemma `mixed:gluing` (`joint_spread`) and the order bound from Theorem A.1 (`II204.provider`).
-/

set_option autoImplicit false

noncomputable section
namespace CandidateII.Mixed

open II105 II106 II107 II108 II150 II151 II153 II154 II155 II156 II157 II159
open scoped Classical

/-- A finite list of distinct elements of a disjoint union splits into two lists. -/
theorem split_list {A B : Type} {m : ℕ} (e : Fin m ↪ A ⊕ B) :
    ∃ (m₁ m₂ : ℕ) (e₁ : Fin m₁ ↪ A) (e₂ : Fin m₂ ↪ B) (σ : Fin m → Fin m₁ ⊕ Fin m₂),
      Function.Injective σ ∧ (∀ k, Sum.map e₁ e₂ (σ k) = e k) ∧
      (∀ i, ∃ k, e k = Sum.inl (e₁ i)) ∧ ∀ i, ∃ k, e k = Sum.inr (e₂ i) := by
  let S := Finset.univ.map e
  have h1 : ∀ i, ∃ k, e k = Sum.inl (II108.enum S.toLeft i) := fun i => by
    obtain ⟨k, -, hk⟩ := Finset.mem_map.mp (Finset.mem_toLeft.mp (II108.enum_mem S.toLeft i))
    exact ⟨k, hk⟩
  have h2 : ∀ i, ∃ k, e k = Sum.inr (II108.enum S.toRight i) := fun i => by
    obtain ⟨k, -, hk⟩ := Finset.mem_map.mp (Finset.mem_toRight.mp (II108.enum_mem S.toRight i))
    exact ⟨k, hk⟩
  have h3 : ∀ k, ∃ x : Fin S.toLeft.card ⊕ Fin S.toRight.card,
      Sum.map (II108.enum S.toLeft) (II108.enum S.toRight) x = e k := by
    intro k
    have hk : e k ∈ S := Finset.mem_map_of_mem _ (Finset.mem_univ k)
    rcases he : e k with x | x
    · obtain ⟨i, hi⟩ := II108.enum_hit (Finset.mem_toLeft.mpr (he ▸ hk))
      exact ⟨Sum.inl i, congrArg Sum.inl hi⟩
    · obtain ⟨i, hi⟩ := II108.enum_hit (Finset.mem_toRight.mpr (he ▸ hk))
      exact ⟨Sum.inr i, congrArg Sum.inr hi⟩
  choose σ hσ using h3
  exact ⟨_, _, II108.enum S.toLeft, II108.enum S.toRight, σ,
    fun k k' h => e.injective ((hσ k).symm.trans ((congrArg _ h).trans (hσ k'))), hσ, h1, h2⟩

variable {K L : Type} [Field K] [CharZero K] [NormedField L] {l q : ℕ} [hp : Fact l.Prime]
  [NormedAlgebra ℚ_[l] L] {I : Type} {G : I → Type}

omit hp in
theorem limit_mono {B B' H H' M : ℕ} (hB : B ≤ B') (hH : H ≤ H') :
    limit l B H M ≤ limit l B' H' M := by
  unfold limit cap
  gcongr

/-- The labels of the joint family. -/
def jointLab (N : I → Set (K × K)) (T : Tags N G) (J r : ℕ) :
    Window N G q T J ⊕ ChainIndex q r → ℕ :=
  Sum.elim (fun u => lab u.val) (fun x => x.val.2)

/-- The joint family of series over `K`. -/
def jointFam {N : I → Set (K × K)} (T : Tags N G) (J : ℕ) {r : ℕ}
    (F : ∀ b : Block N, G b.1 → Germ K) (Es : Fin r → ConstEq l q) :
    Window N G q T J ⊕ ChainIndex q r → PowerSeries K :=
  Sum.elim (fun u => series F u.val) (cSer K Es)

variable [Algebra.IsAlgebraic ℚ K] [IsAlgClosed K] [IsAlgClosure ℚ_[l] L]
variable {C : Type} [Field C] [Algebra (ZMod l) C] [CharP C l] [IsAlgClosed C]
  [Algebra.IsAlgebraic (ZMod l) C]

/-- **The contact estimate of Lemma `mixed:transport` for the joint family.** -/
theorem joint_uniform_contact (t : Data l q I G) (j : K →+* L) (N : I → Set (K × K))
    (F : ∀ b : Block N, G b.1 → Germ K) (hq : 2 ≤ q) (cop : Nat.Coprime q l)
    (tests : II106.tests C t) (w : Setup C q)
    (nodes : ∀ i, ∀ x ∈ N i, ‖j x.1‖ = 1 ∧ ‖j x.2‖ < 1)
    (sol : ∀ b g, solves t b.1 b.2.val g (F b g)) {r : ℕ} (Es : Fin r → ConstEq l q)
    (T : Tags N G) (J : ℕ) : UniformContact (jointLab (q := q) N T J r) (jointFam T J F Es) := by
  obtain ⟨d⟩ := pairExists (l := l) nodes T J
  obtain ⟨a, co⟩ := coherent (t := t) hq d
  have loc := II174.prop21 t hq cop tests w
  have cow : Coherent w.a.pos a := co
  obtain ⟨B, hB⟩ := var_chart C hq cop tests a co F sol
  let B' := max B 1
  let H' := max (high t T) (maxLetter Es)
  obtain ⟨P, hP⟩ := II156.price l B' H'
  let nB : CostPoly := boxPoly l (varWidth a) (varExp t T) + boxPoly l r ((allLetters Es).card + 1)
  refine ⟨price q nB (MvPolynomial.X 1 + MvPolynomial.X 2) (nB + 2 + P), ?_⟩
  intro m D M emb hm hD hM Q nz deg
  let ns := jointLab (q := q) N T J r ∘ emb
  have M0 : 0 < M := by
    refine lt_of_lt_of_le ?_ (hM ⟨0, hm⟩)
    rcases emb ⟨0, hm⟩ with x | x
    · exact x.val.property.1
    · exact x.property.2.1
  obtain ⟨m₁, m₂, e₁, e₂, σ, σi, hσ, h₁, h₂⟩ := split_list emb
  let b := limit l B' H' M
  have b0 : 0 < b := by
    have := hp.out.pos
    unfold b limit cap
    positivity
  have hM₁ : ∀ i, lab (e₁ i).val ≤ M := fun i => by
    obtain ⟨k, hk⟩ := h₁ i
    have := hM k
    rw [hk] at this
    exact this
  have hM₂ : ∀ i, (e₂ i).val.2 ≤ M := fun i => by
    obtain ⟨k, hk⟩ := h₂ i
    have := hM k
    rw [hk] at this
    exact this
  obtain ⟨g, gp, r1, rep, c₁, k₁, ki₁, ky₁, hn₁⟩ := hB m₁ M e₁ hM₁ b
    (limit_mono (le_max_left _ _) (le_max_left _ _))
  obtain ⟨c₂, k₂, ki₂, ky₂, hn₂⟩ := const_chart j hq Es C e₂ hM₂
    (limit_mono (le_max_right _ _) (le_max_right _ _) : _ ≤ b)
  let c := c₁.sum c₂
  -- the number of labels
  have card₁ : (Finset.univ.image fun i => lab (e₁ i).val).card ≤ (Finset.univ.image ns).card := by
    refine Finset.card_le_card fun x hx => ?_
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨k, hk⟩ := h₁ i
    refine Finset.mem_image.mpr ⟨k, Finset.mem_univ _, ?_⟩
    change jointLab N T J r (emb k) = _
    rw [hk]
    rfl
  have card₂ : (Finset.univ.image fun i => (e₂ i).val.2).card ≤ (Finset.univ.image ns).card := by
    refine Finset.card_le_card fun x hx => ?_
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨k, hk⟩ := h₂ i
    refine Finset.mem_image.mpr ⟨k, Finset.mem_univ _, ?_⟩
    change jointLab N T J r (emb k) = _
    rw [hk]
    rfl
  have cn : ((c.n + 1 : ℕ) : ℝ) ≤ cost nB ns D M := by
    have h1 := boxBound (D := D) l (varWidth a) (varExp t T) ns M0
    have h2 := boxBound (D := D) l r ((allLetters Es).card + 1) ns M0
    have e : cost nB ns D M = cost (boxPoly l (varWidth a) (varExp t T)) ns D M +
        cost (boxPoly l r ((allLetters Es).card + 1)) ns D M := by
      unfold II150.cost
      exact map_add _ _ _
    rw [e]
    refine le_trans ?_ (add_le_add h1 h2)
    have h3 : c.n + 1 ≤ (varWidth a * (Finset.univ.image ns).card * (Nat.log l M + 1) ^ varExp t T + 1) +
        (r * (Finset.univ.image ns).card * (Nat.log l M + 1) ^ ((allLetters Es).card + 1) + 1) := by
      have h4 := hn₁.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ card₁))
      have h5 := hn₂.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ card₂))
      change c₁.n + c₂.n + 1 ≤ _
      omega
    exact_mod_cast h3
  -- the reduced coordinates are the coordinates of Lemma `mixed:gluing`
  let key : Fin c.n → Fin g.columns.dim ⊕ CKey (CSite l q) r :=
    glue (Sum.inl ∘ k₁) (Sum.inr ∘ k₂)
  have keyi : Function.Injective key := by
    intro x x'
    refine Fin.addCases (fun i => ?_) (fun i => ?_) x <;>
      refine Fin.addCases (fun i' => ?_) (fun i' => ?_) x'
    · intro h
      change glue _ _ _ = glue _ _ _ at h
      rw [glue_left, glue_left] at h
      rw [ki₁ (Sum.inl.inj h)]
    · intro h
      change glue _ _ _ = glue _ _ _ at h
      rw [glue_left, glue_right] at h
      exact absurd h Sum.inl_ne_inr
    · intro h
      change glue _ _ _ = glue _ _ _ at h
      rw [glue_left, glue_right] at h
      exact absurd h Sum.inr_ne_inl
    · intro h
      change glue _ _ _ = glue _ _ _ at h
      rw [glue_right, glue_right] at h
      rw [ki₂ (Sum.inr.inj h)]
  have keyy : (fun i => PowerSeries.map (resC (l := l) j C) (c.y i)) =
      jointSeries g C hq Es ∘ key := by
    funext x
    refine Fin.addCases (fun i => ?_) (fun i => ?_) x
    · change PowerSeries.map _ (glue _ _ _) = jointSeries g C hq Es (glue _ _ _)
      rw [glue_left, glue_left]
      exact ky₁ i
    · change PowerSeries.map _ (glue _ _ _) = jointSeries g C hq Es (glue _ _ _)
      rw [glue_right, glue_right]
      exact congrArg _ (ky₂ i)
  have spread : ∀ R : TestPoly C c.n, R ≠ 0 →
      germ (fun i => PowerSeries.map (resC (l := l) j C) (c.y i)) R ≠ 0 := by
    intro R hR
    rw [keyy]
    exact joint_spread g a gp r1 rep w hq Es loc cop cow key keyi R hR
  have unitq : (q : C) ≠ 0 := by
    intro h
    have h1 := (CharP.cast_eq_zero_iff C l q).mp h
    exact hp.out.one_lt.ne' (Nat.dvd_one.mp (cop ▸ Nat.dvd_gcd h1 dvd_rfl))
  -- the polynomial in the two lists
  let Q' := MvPolynomial.rename (Option.map σ) Q
  have oi : Function.Injective (Option.map σ) := Option.map_injective σi
  have nz' : Q' ≠ 0 := fun h => nz (MvPolynomial.rename_injective _ oi (h.trans (map_zero _).symm))
  have deg' : Q'.totalDegree ≤ D := (MvPolynomial.totalDegree_rename_le _ _).trans deg
  have ne : Nonempty (Fin m₁ ⊕ Fin m₂) := ⟨σ ⟨0, hm⟩⟩
  have cpos : 0 < c.n := c.pos
  have apos : 1 ≤ l ^ Nat.log l M := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ hp.out.ne_zero)
  obtain ⟨v, hv, h⟩ := c.contact hq unitq cpos apos spread hD Q' nz' deg'
  refine ⟨v, ?_, ?_⟩
  · have e : germ (jointFam T J F Es ∘ emb) Q =
        germ (Sum.elim (fun i => series F (e₁ i).val) fun i => cSer K Es (e₂ i)) Q' := by
      rw [germ_rename]
      congr 1
      funext k
      change jointFam T J F Es (emb k) = _
      rw [← hσ k]
      rcases σ k with x | x <;> rfl
    rw [e]
    exact h
  · have logb := hP (D := D) ns M0
    have hδ : Real.log (((c.n + 1) * b + 2 : ℕ) : ℝ) ≤ cost (nB + 2 + P) ns D M := by
      refine (overhead c.n b b0).trans ?_
      have e : cost (nB + 2 + P) ns D M = cost nB ns D M + 2 + cost P ns D M := by
        unfold II150.cost
        rw [map_add, map_add, map_ofNat]
      rw [e]
      exact add_le_add (add_le_add cn le_rfl) logb
    have hd : Real.log ((l ^ Nat.log l M * D : ℕ) : ℝ) ≤
        cost (MvPolynomial.X 1 + MvPolynomial.X 2) ns D M := by
      simpa [II150.cost] using logPull (l := l) (Nat.pow_log_le_self l M0.ne') hD
    have hbud := budget (q := q) (t := c.n) (ns := ns) hq
      (hD.trans (Nat.le_mul_of_pos_left _ apos)) (Nat.le_add_left 2 _) cn hd hδ
    refine le_trans (Real.log_le_log (by positivity) ?_) hbud
    exact add_le_add le_rfl (Nat.cast_le.mpr hv)

end CandidateII.Mixed
