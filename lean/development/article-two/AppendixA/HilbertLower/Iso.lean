import AppendixA.HilbertLower.Interp
import AppendixA.HilbertUpper.Algebra

/-!
# Choosing `n` equations that keep the selected zeros isolated (mult.tex 296–304)

Over an infinite field, if every zero `a` of `I` gives a minimal prime `m_a` of `J = (g)`, then
`n = card σ` linear combinations `P` of the `g_j` have `m_a` among the minimal primes of `(P)`, in the
multiplier form `s·(X_i − a_i)^N ∈ (P)` with `s(a) ≠ 0`. Each step avoids finitely many primes with a
combination `∑ t^j g_j` (Vandermonde), and lowers the dimension of every component that does not
contain `J`.
-/

namespace A186

open MvPolynomial

noncomputable section

lemma le_sub_one_of_succ_le {a : WithBot ℕ∞} {m : ℕ} (h : a + 1 ≤ (m : WithBot ℕ∞)) :
    a ≤ ((m - 1 : ℕ) : WithBot ℕ∞) := by
  induction a using WithBot.recBotCoe with
  | bot => exact bot_le
  | coe e =>
    induction e using ENat.recTopCoe with
    | top =>
      exfalso
      have : ((⊤ : ℕ∞) : WithBot ℕ∞) + 1 = ((⊤ : ℕ∞) : WithBot ℕ∞) := rfl
      rw [this] at h
      exact absurd (WithBot.coe_le_coe.mp h) (by simp)
    | coe j =>
      have h' : j + 1 ≤ m := by exact_mod_cast h
      have h3 : j ≤ m - 1 := by omega
      exact WithBot.coe_le_coe.mpr (Nat.cast_le.mpr h3)

/-- Strict inclusion of primes lowers the dimension of the quotient. -/
lemma dim_succ_le_of_lt {R : Type*} [CommRing R] {Q Q' : Ideal R} [Q.IsPrime] (h : Q < Q') :
    ringKrullDim (R ⧸ Q') + 1 ≤ ringKrullDim (R ⧸ Q) := by
  obtain ⟨f, hf', hf⟩ := SetLike.exists_of_lt h
  have hne : Ideal.Quotient.mk Q f ∈ nonZeroDivisors (R ⧸ Q) :=
    mem_nonZeroDivisors_of_ne_zero (by rwa [Ne, Ideal.Quotient.eq_zero_iff_mem])
  have h1 := ringKrullDim_quotient_succ_le_of_nonZeroDivisor hne
  have hker : Ideal.span {Ideal.Quotient.mk Q f} ≤ RingHom.ker (Ideal.Quotient.factor h.le) := by
    rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, RingHom.mem_ker,
      Ideal.Quotient.factor_mk, Ideal.Quotient.eq_zero_iff_mem]
    exact hf'
  have hsurj : Function.Surjective (Ideal.Quotient.lift _ (Ideal.Quotient.factor h.le) hker) := by
    intro x
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact ⟨Ideal.Quotient.mk _ (Ideal.Quotient.mk _ y), rfl⟩
  have h2 := ringKrullDim_le_of_surjective _ hsurj
  exact (add_le_add h2 le_rfl).trans h1

variable {F : Type*} [Field F]

/-- Avoiding finitely many primes with one combination `∑ t^j g_j`. -/
lemma exists_avoid [Infinite F] {R : Type*} [CommRing R] [Algebra F R] {r : ℕ} (g : Fin r → R)
    (𝒬 : Set (Ideal R)) (h𝒬 : 𝒬.Finite) (hg : ∀ Q ∈ 𝒬, ∃ j, g j ∉ Q) :
    ∃ t : F, ∀ Q ∈ 𝒬, ∑ j : Fin r, t ^ (j : ℕ) • g j ∉ Q := by
  classical
  set lam : ℕ → F := ⇑(Infinite.natEmbedding F) with hlam
  have hinj : Function.Injective lam := (Infinite.natEmbedding F).injective
  have hfin : ∀ Q ∈ 𝒬, {i : ℕ | A173.ubar g lam i ∈ Q}.Finite := by
    intro Q hQ
    by_contra hinf
    obtain ⟨W, hWsub, hWcard⟩ := Set.Infinite.exists_subset_card_eq hinf r
    obtain ⟨j, hj⟩ := hg Q hQ
    have hv := A173.vandermonde_span (k := F) (fun l => Ideal.Quotient.mk Q (g l)) hinj
      (W := W) (by rw [Fintype.card_coe, hWcard]) (ν := fun w => (w : ℕ)) Subtype.val_injective j
    have hzero : ∀ w : W, A173.ubar (fun l => Ideal.Quotient.mk Q (g l)) lam (w : ℕ) = 0 := by
      intro w
      have hw : (w : ℕ) ∈ {i : ℕ | A173.ubar g lam i ∈ Q} := hWsub w.2
      have : A173.ubar (fun l => Ideal.Quotient.mk Q (g l)) lam (w : ℕ) =
          Ideal.Quotient.mk Q (A173.ubar g lam w) := by
        simp only [A173.ubar, map_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [Algebra.smul_def, Algebra.smul_def, map_mul]
        rfl
      rw [this, Ideal.Quotient.eq_zero_iff_mem]
      exact hw
    have hrange : Set.range (A173.ubar (fun l => Ideal.Quotient.mk Q (g l)) lam ∘ fun w : W => (w : ℕ))
        ⊆ {0} := by
      rintro _ ⟨w, rfl⟩
      exact hzero w
    have := Submodule.span_mono (R := F) hrange hv
    rw [Submodule.span_singleton_eq_bot.mpr rfl, Submodule.mem_bot,
      Ideal.Quotient.eq_zero_iff_mem] at this
    exact hj this
  have hS : (⋃ Q ∈ 𝒬, {i : ℕ | A173.ubar g lam i ∈ Q}).Finite := h𝒬.biUnion hfin
  obtain ⟨i, hi⟩ := Infinite.exists_notMem_finset hS.toFinset
  refine ⟨lam i, fun Q hQ hmem => hi ?_⟩
  rw [Set.Finite.mem_toFinset, Set.mem_iUnion₂]
  exact ⟨Q, hQ, hmem⟩

variable {σ : Type*} [Fintype σ]

local notation "Rs" => MvPolynomial σ F

/-- `n = card σ` combinations of `g` keeping every zero of `I` isolated (mult.tex 296–304). -/
theorem exists_iso [Infinite F] {r : ℕ} (g : Fin r → Rs) (I : Ideal Rs) (hgI : ∀ j, g j ∈ I)
    (hmin : ∀ a : σ → F, (∀ f ∈ I, eval a f = 0) →
      RingHom.ker (eval a) ∈ (Ideal.span (Set.range g)).minimalPrimes) :
    ∃ P : Fin (Fintype.card σ) → Rs, (∀ i, P i ∈ Submodule.span F (Set.range g)) ∧
      ∀ a : σ → F, (∀ f ∈ I, eval a f = 0) →
        ∃ s : Rs, eval a s ≠ 0 ∧ ∃ N, 1 ≤ N ∧
          ∀ i : σ, s * (X i - C (a i)) ^ N ∈ Ideal.span (Set.range P) := by
  classical
  set n := Fintype.card σ with hn
  set J := Ideal.span (Set.range g) with hJ
  have hdimR : ringKrullDim Rs = n := by
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field, zero_add,
      ENat.card_eq_coe_fintype_card]
    rfl
  have key : ∀ k ≤ n, ∃ P : Fin k → Rs, (∀ i, P i ∈ Submodule.span F (Set.range g)) ∧
      ∀ Q ∈ (Ideal.span (Set.range P)).minimalPrimes,
        J ≤ Q ∨ ringKrullDim (Rs ⧸ Q) ≤ ((n - k : ℕ) : WithBot ℕ∞) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨Fin.elim0, fun i => i.elim0, fun Q _ => Or.inr ?_⟩
      rw [Nat.sub_zero, ← hdimR]
      exact ringKrullDim_le_of_surjective _ Ideal.Quotient.mk_surjective
    | succ k ih =>
      intro hk
      obtain ⟨P, hPg, hP⟩ := ih (by omega)
      set 𝒬 := {Q | Q ∈ (Ideal.span (Set.range P)).minimalPrimes ∧ ¬ J ≤ Q} with h𝒬
      have h𝒬fin : 𝒬.Finite :=
        (Ideal.finite_minimalPrimes_of_isNoetherianRing _ _).subset fun Q hQ => hQ.1
      have hg𝒬 : ∀ Q ∈ 𝒬, ∃ j, g j ∉ Q := by
        intro Q hQ
        by_contra hall
        push Not at hall
        exact hQ.2 (Ideal.span_le.mpr (by rintro _ ⟨j, rfl⟩; exact hall j))
      obtain ⟨t, ht⟩ := exists_avoid (F := F) g 𝒬 h𝒬fin hg𝒬
      set h := ∑ j : Fin r, t ^ (j : ℕ) • g j with hh
      have hhg : h ∈ Submodule.span F (Set.range g) :=
        Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
      refine ⟨Fin.snoc P h, fun i => ?_, fun Q' hQ' => ?_⟩
      · refine Fin.lastCases ?_ (fun i => ?_) i
        · rw [Fin.snoc_last]; exact hhg
        · rw [Fin.snoc_castSucc]; exact hPg i
      · have hQ'p : Q'.IsPrime := hQ'.1.1
        have hle : Ideal.span (Set.range P) ≤ Q' := by
          refine le_trans (Ideal.span_mono ?_) hQ'.1.2
          rintro _ ⟨i, rfl⟩
          exact ⟨i.castSucc, Fin.snoc_castSucc _ _ _⟩
        obtain ⟨Q, hQ, hQQ'⟩ := Ideal.exists_minimalPrimes_le hle
        rcases hP Q hQ with hJQ | hdim
        · exact Or.inl (hJQ.trans hQQ')
        · by_cases hJQ' : J ≤ Q'
          · exact Or.inl hJQ'
          right
          have hQp : Q.IsPrime := hQ.1.1
          have hJQ : ¬ J ≤ Q := fun h' => hJQ' (h'.trans hQQ')
          have hhQ : h ∉ Q := ht Q ⟨hQ, hJQ⟩
          have hhQ' : h ∈ Q' := hQ'.1.2 (Ideal.subset_span ⟨Fin.last k, Fin.snoc_last _ _⟩)
          have hlt : Q < Q' := lt_of_le_of_ne hQQ' (fun e => hhQ (e ▸ hhQ'))
          have h1 := (dim_succ_le_of_lt hlt).trans hdim
          have h2 := le_sub_one_of_succ_le h1
          rwa [show n - k - 1 = n - (k + 1) by omega] at h2
  obtain ⟨P0, hP0g, hP0⟩ := key n le_rfl
  refine ⟨P0, hP0g, fun a ha => ?_⟩
  set m := RingHom.ker (eval a : Rs →+* F) with hm
  have hmmax : m.IsMaximal := RingHom.ker_isMaximal_of_surjective _ fun c => ⟨C c, eval_C c⟩
  have hPJ : Ideal.span (Set.range P0) ≤ J := by
    rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    exact Submodule.span_le_restrictScalars F Rs _ (hP0g i)
  have hJm : J ≤ m := by
    rw [hJ, Ideal.span_le]
    rintro _ ⟨j, rfl⟩
    exact ha _ (hgI j)
  have honly : ∀ Q ∈ (Ideal.span (Set.range P0)).minimalPrimes, Q ≤ m → Q = m := by
    intro Q hQ hQm
    have hQp : Q.IsPrime := hQ.1.1
    rcases hP0 Q hQ with hJQ | hdim
    · exact le_antisymm hQm ((hmin a ha).2 ⟨hQp, hJQ⟩ hQm)
    · by_contra hne
      have h1 := (dim_succ_le_of_lt (lt_of_le_of_ne hQm hne)).trans hdim
      have h0 : (0 : WithBot ℕ∞) ≤ ringKrullDim (Rs ⧸ m) := ringKrullDim_nonneg_of_nontrivial
      rw [Nat.sub_self] at h1
      have := (add_le_add h0 (le_refl (1 : WithBot ℕ∞))).trans h1
      norm_num at this
  set O := (Ideal.finite_minimalPrimes_of_isNoetherianRing Rs
    (Ideal.span (Set.range P0))).toFinset.erase m with hO
  have hsQ : ∀ Q ∈ O, ∃ s ∈ Q, s ∉ m := by
    intro Q hQ
    rw [hO, Finset.mem_erase, Set.Finite.mem_toFinset] at hQ
    by_contra hall
    push Not at hall
    exact hQ.1 (honly Q hQ.2 hall)
  choose! sQ hsQmem hsQm using hsQ
  set s := ∏ Q ∈ O, sQ Q with hs
  have hsm : s ∉ m := by
    rw [hs]
    intro hmem
    have := hmmax.isPrime
    obtain ⟨Q, hQ, hQm⟩ := Ideal.IsPrime.prod_mem_iff.mp hmem
    exact hsQm Q hQ hQm
  have hrad : ∀ i : σ, s * (X i - C (a i)) ∈ (Ideal.span (Set.range P0)).radical := by
    intro i
    rw [← Ideal.sInf_minimalPrimes, Submodule.mem_sInf]
    intro Q hQ
    by_cases hQm : Q = m
    · subst hQm
      refine Ideal.mul_mem_left _ _ ?_
      rw [hm, RingHom.mem_ker, map_sub, eval_X, eval_C, sub_self]
    · have hQO : Q ∈ O := by
        rw [hO, Finset.mem_erase, Set.Finite.mem_toFinset]
        exact ⟨hQm, hQ⟩
      refine Ideal.mul_mem_right _ _ ?_
      exact Ideal.mem_of_dvd _ (Finset.dvd_prod_of_mem _ hQO) (hsQmem Q hQO)
  choose Ni hNi using hrad
  set N := ∑ i, Ni i + 1 with hN
  refine ⟨s ^ N, ?_, N, by omega, fun i => ?_⟩
  · rw [map_pow]
    exact pow_ne_zero _ (fun h0 => hsm (by rw [hm, RingHom.mem_ker]; exact h0))
  · have hle : Ni i ≤ N := by
      have := Finset.single_le_sum (fun j _ => Nat.zero_le (Ni j)) (Finset.mem_univ i)
      omega
    rw [← mul_pow, ← Nat.sub_add_cancel hle, pow_add]
    exact Ideal.mul_mem_left _ _ (hNi i)

end

end A186
