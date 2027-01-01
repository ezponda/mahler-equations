import Core.Contact
noncomputable section
namespace II108
open II105 II106 II107 MvPolynomial Finset
open scoped Classical
variable {K E : Type} [Field K] [Field E]
theorem germMap (ι : E →+* K) {J : Type} (Z : J → PowerSeries E)
    (Q : MvPolynomial (Option J) E) :
    germ (PowerSeries.map ι ∘ Z) (MvPolynomial.map ι Q) = PowerSeries.map ι (germ Z Q) := by
  induction Q using induction_on with
  | C a =>
    simp only [germ,map_C,aeval_C]
    change PowerSeries.C (ι a) = PowerSeries.map ι (PowerSeries.C a)
    simp
  | add P Q hp hq => unfold germ at *; rw [map_add,map_add,map_add,map_add,hp,hq]
  | mul_X P i hp =>
    unfold germ at *
    rw [map_mul,map_X,map_mul,map_mul,aeval_X,aeval_X,map_mul,hp]
    cases i <;> simp
theorem degreeMap {J : Type} (ι : E →+* K) (P : MvPolynomial J E) :
    (MvPolynomial.map ι P).totalDegree = P.totalDegree := by
  rw [totalDegree,support_map_of_injective P ι.injective];rfl

theorem descend {U : Type} (ι : E →+* K) (Z : U → PowerSeries E) (lab : U → ℕ)
    (h : UniformContact lab (PowerSeries.map ι ∘ Z)) : UniformContact lab Z := by
  obtain ⟨B,hB⟩ := h
  refine ⟨B,?_⟩
  intro m D L i hm hd hl P hn hp
  have nz := (map_ne_zero_iff (MvPolynomial.map ι) (MvPolynomial.map_injective ι ι.injective)).mpr hn
  obtain ⟨n,hne,hw⟩ := hB m D L i hm hd hl _ nz ((degreeMap ι P).le.trans hp)
  change PowerSeries.coeff n (germ (PowerSeries.map ι ∘ (Z ∘ i)) (MvPolynomial.map ι P)) ≠ 0 at hne
  rw [germMap,PowerSeries.coeff_map] at hne
  exact ⟨n,fun h => hne (by rw [h,map_zero]),hw⟩

variable [CharZero K] {l q : ℕ} [Fact l.Prime]
    {I : Type} {G : I → Type} {t : Data l q I G} {N : I → Set (K × K)}
    {α : K} {H : ℕ}
abbrev Used (s : Finset (Good t N α H)) := {u : Good t N α H // ∃ k, u ∈ levels s k}
variable (s : Finset (Good t N α H))
def listed (k : ℕ) : Fin (levels s k).card ↪ Used s where
  toFun i := ⟨idx s k i,k,enum_mem _ _⟩
  inj' := fun _ _ he => (idx s k).injective (congrArg (fun u : Used s => u.val) he)
def label (u : Used s) := lab u.val.val
theorem contactTower (act : active t N) (hq : 2 ≤ q) (hl : Nat.Coprime q l)
    (Z : Used s → PowerSeries E) (h : UniformContact (label s) Z) :
    ContactInput (tower s act hq hl).size (fun k => Z ∘ listed s k) := by
  obtain ⟨p,hp⟩ := sizePoly s act hq hl
  apply convertContact (label s) Z h _ (listed s) (fun k => base s * grow s ^ k) _ _ p
    (Polynomial.C (Real.log (base s)) + Polynomial.X * Polynomial.C (Real.log (grow s))) hp
  · intro k
    simp only [Polynomial.eval_add,Polynomial.eval_C,Polynomial.eval_mul,Polynomial.eval_X,
      Nat.cast_mul,Nat.cast_pow,Real.log_mul (show (base s : ℝ) ≠ 0 by unfold base; positivity)
        (show (grow s : ℝ)^k ≠ 0 by unfold grow; positivity),Real.log_pow]
    exact le_rfl
  · intro k
    unfold base grow
    exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  · intro k i
    obtain ⟨_,_,_,_,_,_,_,he⟩ := reach s act k (idx s k i) (enum_mem _ _)
    exact he

def plain (F : ∀ b : Block N, G b.1 → Germ K) (z : Index q G N) :=
  let (g,_,j,r,c) := z.val.2
  theta^[j] (hassePair r c (F z.val.1 g))
def series (F : ∀ b : Block N, G b.1 → Germ K) (z : Index q G N) :=
  PowerSeries.expand (lab z) z.property.1.ne' (plain F z)
variable [Algebra K ℂ]
theorem seriesVal (F : ∀ b : Block N, G b.1 → Germ K) (hq : 2 ≤ q)
    (sol : ∀ b g, solves t b.1 b.2.val g (F b g)) (hz : ‖algebraMap K ℂ α‖ < 1)
    (k : ℕ) (u : Used s) :
    atVal ((algebraMap K ℂ α ^ q^H) ^ q^k) (series F u.val.val)
      (valAt N α F (H+k) u.val.val) := by
  unfold series
  apply atVal.expandAt
  have le : 0 < lab u.val.val := u.val.val.property.1
  constructor
  · apply converges t _ _ _ _ (sol _ _) hq
    simp only [norm_pow]
    exact pow_lt_one₀ (by positivity)
      (pow_lt_one₀ (by positivity) (pow_lt_one₀ (norm_nonneg _) hz (by positivity)) (by positivity)) le.ne'
  · simp only [ev,term,plain,valAt,lab,pow_add,pow_mul]
