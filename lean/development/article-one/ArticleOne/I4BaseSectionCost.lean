import ArticleOne.I4BaseJetCost
noncomputable section
namespace I4Base.First
open ArticleI I4Dispersa I4Base.Reduction Finset PowerSeries Real
open scoped Classical
variable {K J : Type} [Field K] [NumberField K] [Fintype J] {S : Alphabet}
    {B : J → MvPowerSeries S K} {m d : ℕ}

def depth (N : ℕ) := ⌈log (N+1:ℝ)/log 2⌉₊+1

theorem deep (hs : PrimeSet S) {x : S →₀ ℕ} {N : ℕ} (h : index S x ≤ N) :
    size x < depth N := by
  apply Nat.lt_succ_of_le
  apply Nat.cast_le (α := ℝ) |>.mp
  apply le_trans _ (Nat.le_ceil _)
  rw [le_div_iff₀ (by positivity),← log_pow]
  apply log_le_log (by positivity)
  exact_mod_cast (sizeBound hs x).trans (h.trans (Nat.le_succ _))

def column (P : SectionBasis B m d) (U : ℝ) (i : Fin P.R) :=
  PowerSeries.mk fun n => cut (cols P) U n i

theorem mapColumn (P : SectionBasis B m d) (U : ℝ) (τ : K →+* ℂ) (i : Fin P.R) :
    PowerSeries.map τ (column P U i) = genuine (cols P) U τ i := by
  ext n; simp [column,genuine]

theorem sectionCost (w : Model B) (hs : PrimeSet S) :
    ∃ (a : ℕ) (C : ℝ), 0 < a ∧ 0 ≤ C ∧ ∀ (N : ℕ),
      ((a^depth N:ℕ):ℝ) ≤ exp (depth N*C) ∧
      ∀ {m d} (P : SectionBasis B m d) (U : ℝ) i,
        Budget N (a^depth N) (depth N*C) 1 (column P U i) := by
  obtain ⟨u,T,cp,h⟩ := presentation w.ha w.D w.hd w.C
    (fun i => (w.num i).imp fun _ h => h.2)
  let a := w.a^u
  let L := max T (a:ℝ)
  have l := cp.trans (le_max_left T (a:ℝ))
  have g (N : ℕ) : exp (depth N * log L) = L ^ depth N := by
    rw [exp_nat_mul,exp_log (zero_lt_one.trans_le l)]
  refine ⟨a,log L,pow_pos w.ha _,log_nonneg l,fun N => ⟨?_,?_⟩⟩
  · rw [g,Nat.cast_pow]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (le_max_right _ _) _
  intro m d P U i n hn
  rw [pow_one,Nat.cast_one,one_mul,column,coeff_mk]
  by_cases e : ∃ x, index S x = n ∧ U ≤ weight (primes S) x
  · obtain ⟨x,rfl,hx⟩ := e
    rw [cut_at hs _ x hx]
    change IntegralHouse (_ * (if (index S x:ZMod m) = P.res i then
      MvPowerSeries.coeff x (B (P.src i)) else 0)) _
    split
    · have v := (h (P.src i) (depth N) x (deep hs hn)).intoSized w.ha
      rw [map_mul,map_pow,map_pow,map_natCast,← MvPowerSeries.coeff_map,w.link] at v
      obtain ⟨y,ey,b⟩ := v
      unfold a
      rw [Nat.cast_pow,Nat.cast_pow]
      exact ⟨y,ey.symm,fun τ => by rw [g]; exact (b τ).trans (pow_le_pow_left₀
        (zero_le_one.trans cp) (le_max_left _ _) _)⟩
    · rw [mul_zero]; exact IntegralHouse.zero _
  · simp [cut,e]; exact IntegralHouse.zero _
end I4Base.First
