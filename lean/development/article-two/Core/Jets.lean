import Core.Bound
noncomputable section
namespace II107
open PowerSeries II105 II106
variable {K : Type} [Field K] [CharZero K] {l q : ℕ} [Fact l.Prime]
    {I : Type} {G : I → Type} (t : Data l q I G)
theorem pairBranch (i : I) (x : K × K) (d r s : ℕ) (f : Germ K) :
    hassePair r s (branch t i x d * f) =
    (weight t i x d).toPowerSeries * hassePair r s f +
    (if d = l ∧ 0 < r then (liftP K (t.B i)).toPowerSeries * hassePair (r-1) s f else 0) +
    (if d = 1 ∧ 0 < s then (liftP K (t.D i)).toPowerSeries * hassePair r (s-1) f else 0) := by
  have ne : l ≠ 1 := (Fact.out : l.Prime).ne_one
  by_cases hd : d = 1
  · subst d
    cases s <;> simp [branch,constP,hassePair,add_mul,mul_assoc,coeff_C_mul,Ne.symm ne]
  · by_cases he : d = l
    · subst d
      cases r <;> simp [branch,constP,hassePair,add_mul,mul_assoc,coeff_C_mul,hd]
    · simp [branch,hassePair,add_mul,coeff_C_mul,hd,he]

theorem pairEq (i : I) (x : K × K) (g : G i) (f : Germ K) (h : solves t i x g f) (r s : ℕ) :
    hassePair r s f =
    (if r = 0 ∧ s = 0 then input t K i g else 0) +
    ∑ d ∈ alphabet t i, hassePair r s (branch t i x d * II106.subst (q*d) f) := by
  have eq := congrArg (hassePair r s) (((fixed t i x g f).mp h).2)
  by_cases hr : r = 0 <;> by_cases hs : s = 0 <;> simpa [op,hassePair,liftZ,coeff_C,hr,hs] using eq

variable [Algebra K ℂ]
theorem converges (i : I) (x : K × K) (g : G i) (f : Germ K) (h : solves t i x g f)
    (hq : 2 ≤ q) (j r s : ℕ) {z : ℂ} (hz : ‖z‖ < 1) :
    conv z (theta^[j] (hassePair r s f)) := by
  obtain ⟨R,hr,hr'⟩ := exists_between hz
  have rp : 0 < R := lt_of_le_of_lt (norm_nonneg _) hr
  have hrz : ‖(R:ℂ)‖ < 1 := by simpa [Real.norm_eq_abs,abs_of_pos rp] using hr'
  let U := (fun m : ℕ × ℕ => hassePair m.1 m.2 f) ''
    (Set.Iic r ×ˢ Set.Iic s)
  have fin : U.Finite := ((Set.finite_Iic r).prod (Set.finite_Iic s)).image _
  have mem (a b : ℕ) (ha : a ≤ r) (hb : b ≤ s) : hassePair a b f ∈ U :=
    ⟨(a,b),⟨ha,hb⟩,rfl⟩
  have zero : small (R:ℂ) U 0 := ofConv (by simp [conv,term])
  have all : ∀ F ∈ U, small (R:ℂ) U F := by
    rintro _ ⟨⟨a,b⟩,⟨ha,hb⟩,rfl⟩
    change a ≤ r at ha
    change b ≤ s at hb
    change small _ _ (hassePair a b f)
    rw [pairEq t i x g f h a b]
    apply small.add
    · split
      · exact ofConv (inputConv t i g hrz)
      · exact zero
    apply small.sum
    intro d hd
    have big := letter t i hq d hd
    have nz : q*d ≠ 0 := by omega
    rw [pairBranch]
    simp only [II106.subst,dif_pos nz,hasse_expandParameters]
    apply small.add
    · apply small.add
      · exact (shrink hrz (mem a b ha hb) _ big).poly _
      · split
        · exact (shrink hrz (mem (a-1) b (by omega) hb) _ big).poly _
        · exact zero
    · split
      · exact (shrink hrz (mem a (b-1) ha (by omega)) _ big).poly _
      · exact zero
  obtain ⟨B,hB⟩ := uniform fin all
  apply jetSum hr j
  refine ⟨B, ?_⟩
  intro n
  simpa [term,norm_mul,norm_pow,Real.norm_eq_abs,abs_of_pos rp] using hB n _ (mem r s le_rfl le_rfl)

theorem valAtSummable (N : I → Set (K × K)) (α : K) (F : ∀ b : Block N, G b.1 → Germ K)
    (h : ∀ b g, solves t b.1 b.2.val g (F b g)) (hq : 2 ≤ q)
    (ha : ‖algebraMap K ℂ α‖ < 1) (H : ℕ) (z : Index q G N) :
    let (g,n,j,r,s) := z.val.2
    let f := theta^[j] (hassePair r s (F z.val.1 g))
    Summable (fun k : ℕ => ‖algebraMap K ℂ (coeff k f) * (algebraMap K ℂ α)^(q^H*n*k)‖) := by
  rcases z with ⟨⟨b,g,n,j,r,s⟩,hn,hc⟩
  change 0 < n at hn
  have hz : ‖algebraMap K ℂ α ^ (q^H*n)‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) ha (by positivity)
  simpa only [conv,term,pow_mul] using converges t _ _ _ _ (h b g) hq j r s hz
