import ArticleOne.I4ContactoExclude
open ArticleI ArticleI.Manuscript Real Filter Topology Finset
open scoped Classical
namespace I4Contacto.Effective
noncomputable section
variable {S : Alphabet} {ι : Type} [Fintype ι]

def direction (a : Expn S) (p : S) : ℝ := a p * log (p.val:ℝ) / log (index S a)

def LimitCover (allow : ℕ → Prop) (b : ι → S → ℝ) :=
  ∀ (a : ℕ → Expn S), (∀ n, allow (index S (a n))) →
    Tendsto (fun n => index S (a n)) atTop atTop →
    ∀ x : S → ℝ, Tendsto (fun n => direction (a n)) atTop (𝓝 x) → ∃ i, ∀ p, b i p ≤ x p

lemma logProduct (hs : PrimeSet S) (a : Expn S) :
    log (index S a) = ∑ p : S, a p * log (p.val:ℝ) := by
  unfold index
  rw [Nat.cast_prod,log_prod (fun p _ => by exact_mod_cast (pow_pos (hs _ p.property).pos (a p)).ne')]
  simp only [Nat.cast_pow,log_pow]

lemma bounded (hs : PrimeSet S) (a : Expn S) : direction a ∈ Set.Icc (0:S → ℝ) 1 := by
  constructor
  · intro p
    exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (log_natCast_nonneg _)) (log_natCast_nonneg _)
  intro p
  change _ ≤ (1:ℝ)
  unfold direction
  by_cases z : log (index S a) = 0
  · simp [z]
  rw [div_le_iff₀ (lt_of_le_of_ne (log_natCast_nonneg _) (Ne.symm z)),one_mul,logProduct hs]
  exact single_le_sum (f:=fun p : S => a p*log (p.val:ℝ))
    (fun p _ => mul_nonneg (Nat.cast_nonneg _) (log_natCast_nonneg _)) (mem_univ p)

theorem eventuallyCovered (hs : PrimeSet S) {allow : ℕ → Prop} {b : ι → S → ℝ}
    (cover : LimitCover allow b) (pb : ∀ i p, 0 ≤ b i p) {r : ℝ} (lt : r < 1) :
    ∃ N : ℕ, ∀ a : Expn S, allow (index S a) → N ≤ index S a →
      ∃ i, ∀ p, r*b i p ≤ direction a p := by
  by_contra! h
  choose a ok big bad using h
  obtain ⟨x,_,φ,inc,t⟩ := isCompact_Icc.tendsto_subseq (fun n => bounded hs (a n))
  have large : Tendsto (fun n => index S (a (φ n))) atTop atTop :=
    tendsto_atTop_mono (fun n => big (φ n)) inc.tendsto_atTop
  obtain ⟨i,hi⟩ := cover (a ∘ φ) (fun n => ok _) large x t
  have good : ∀ᶠ n in atTop, ∀ p, r*b i p ≤ direction (a (φ n)) p := by
    apply eventually_all.mpr
    intro p
    rcases (pb i p).eq_or_lt with z|pos
    · exact Eventually.of_forall fun n => by rw [← z,mul_zero]; exact (bounded hs _).1 p
    have l := lt_of_lt_of_le (mul_lt_of_lt_one_left pos lt) (hi p)
    exact ((tendsto_pi_nhds.mp t p).eventually (le_mem_nhds l))
  obtain ⟨n,hn⟩ := good.exists
  obtain ⟨p,hp⟩ := bad (φ n) i
  exact hp.not_ge (hn p)
