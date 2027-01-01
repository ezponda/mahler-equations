import ArticleOne.I4BaseIntegral
noncomputable section
namespace I4Base.Reduction
open NumberField Finset Real Filter I4Dispersa ArticleI MvPowerSeries
open scoped NumberField Classical
variable {K J : Type} [Field K] [NumberField K] [Fintype J] {S : Alphabet}
    {B : J → MvPowerSeries S K}

theorem finiteSized (s : Finset K) :
    ∃ (D : ℕ) (C : ℝ), 0 < D ∧ (D:ℝ) ≤ C ∧ ∀ x ∈ s, Sized ((D:K)*x) C := by
  obtain ⟨a,ha,t⟩ := spread s
  choose z hz using fun x : s => t x x.property
  obtain ⟨u,L,_,h⟩ := finiteCover (univ.image z) ha
  refine ⟨a^u,max ((a:ℝ)^u) L,pow_pos ha _,by simp,fun x hx => ?_⟩
  have v := ((h _ (mem_image_of_mem z (mem_univ (⟨x,hx⟩ : s)))).intoSized ha).mono (le_max_right ((a:ℝ)^u) L)
  rw [map_mul,map_pow,map_natCast,hz] at v
  rw [Nat.cast_pow]
  exact v

theorem Model.cutSized (w : Model B) (hs : PrimeSet S) :
    ∃ (D : ℕ) (C : ℝ), 0 < D ∧ (D:ℝ) ≤ C ∧ ∀ (i : J) N n, n < N →
      Sized ((D:K)^N*cut B 0 n i) (C^N) := by
  obtain ⟨u,C,cp,h⟩ := presentation w.ha w.D w.hd w.C
    (fun i => (w.num i).imp fun _ h => h.2)
  refine ⟨w.a^u,max ((w.a:ℝ)^u) C,pow_pos w.ha _,by simp,fun i N n l => ?_⟩
  by_cases e : ∃ x, index S x = n
  · obtain ⟨x,rfl⟩ := e
    have d := (Nat.lt_two_pow_self.trans_le (sizeBound hs x)).trans l
    have v := (h i N x d).intoSized w.ha
    rw [map_mul,map_pow,map_pow,map_natCast,← coeff_map,w.link] at v
    rw [Nat.cast_pow,cut_at hs _ x (nonnegWeight hs x)]
    exact v.mono (pow_le_pow_left₀ (zero_le_one.trans cp) (le_max_right _ _) _)
  · have t : ¬∃ x, index S x = n ∧ 0 ≤ weight (primes S) x :=
      fun ⟨x,e',_⟩ => e ⟨x,e'⟩
    simp [cut,t]
    exact sizedZero (by positivity)
end I4Base.Reduction
