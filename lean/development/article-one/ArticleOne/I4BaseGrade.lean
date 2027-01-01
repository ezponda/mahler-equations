import ArticleOne.I4BaseEvaluation
import ArticleOne.I4DispersaTail
noncomputable section
namespace I4Base.First
open ArticleI I4Dispersa I4Base.Reduction Finset PowerSeries
open scoped Classical
variable {m : ℕ} {ι J K : Type} [Field K] [Fintype J] {S : Alphabet}
    {B : J → MvPowerSeries S K} {d : ℕ} {r s : ZMod m}

def Grade (r : ZMod m) (F : PowerSeries ℂ) :=
  ∀ n : ℕ, coeff n F ≠ 0 → (n : ZMod m) = r

theorem unitGrade : Grade (0 : ZMod m) 1 := by
  intro n h
  by_cases e : n = 0
  · simp [e]
  · simp [coeff_one,e] at h

theorem Grade.mul {F G : PowerSeries ℂ} (h : Grade r F) (g : Grade s G) :
    Grade (r+s) (F*G) := by
  intro n b
  rw [coeff_mul] at b
  obtain ⟨x,hx,t⟩ := exists_ne_zero_of_sum_ne_zero b
  rw [← HasAntidiagonal.mem_antidiagonal.mp hx,Nat.cast_add,h _ (left_ne_zero_of_mul t),
    g _ (right_ne_zero_of_mul t)]

theorem Grade.pow {F : PowerSeries ℂ} (h : Grade r F) (n : ℕ) : Grade ((n:ZMod m)*r) (F^n) := by
  induction n with
  | zero => simpa using (unitGrade (m := m))
  | succ n ih =>
    rw [pow_succ,Nat.cast_succ,add_mul,one_mul]
    exact ih.mul h

theorem gradeProd (F : ι → PowerSeries ℂ) (b : ι → ZMod m)
    (h : ∀ i, Grade (b i) (F i)) (s : Finset ι) :
    Grade (∑ i ∈ s, b i) (∏ i ∈ s, F i) := by
  induction s using Finset.induction_on with
  | empty => simpa using (unitGrade (m := m))
  | @insert i t hi ih =>
    rw [sum_insert hi,prod_insert hi]
    exact (h i).mul ih

theorem gradeG (hs : PrimeSet S) (P : SectionBasis B m d) (U : ℝ) (τ : K →+* ℂ)
    (j : Fin P.R) : Grade (P.res j) (genuine (cols P) U τ j) := by
  intro n h
  rw [genuine,coeff_mk] at h
  by_cases e : ∃ a, index S a = n ∧ U ≤ weight (primes S) a
  · obtain ⟨x,rfl,hx⟩ := e
    rw [cut_at hs _ x hx] at h
    by_contra v
    simp [cols,sections,part,MvPowerSeries.coeff_apply,v] at h
  · simp [cut,e] at h

variable {I : Type} [Fintype I]

def Aligned (b : ι → ZMod m) (t : I → ℕ) (e : I → ι →₀ ℕ) :=
  ∀ j, (t j : ZMod m) + ∑ i ∈ (e j).support, ((e j i:ℕ) : ZMod m)*b i = 0

theorem multiple (F : ι → PowerSeries ℂ) (b : ι → ZMod m)
    (g : ∀ i, Grade (b i) (F i)) (t : I → ℕ) (e : I → ι →₀ ℕ) (z : I → ℂ)
    (a : Aligned b t e) (n : ℕ) (h : coeff n (auxiliary F t e z) ≠ 0) : m ∣ n := by
  rw [auxiliary,map_sum] at h
  obtain ⟨j,_,nz⟩ := exists_ne_zero_of_sum_ne_zero h
  rw [map_smul,smul_eq_mul] at nz
  have x : Grade (1 : ZMod m) X := by
    intro k t
    by_cases v : k = 1
    · simp [v]
    · simp [coeff_X,v] at t
  have y := gradeProd (fun i => F i ^ e j i) (fun i => (e j i:ZMod m)*b i)
    (fun i => (g i).pow _) (e j).support
  have v := (y.mul (x.pow (t j))) n (right_ne_zero_of_mul nz)
  rw [mul_one,add_comm,a j] at v
  exact (ZMod.natCast_eq_zero_iff _ _).mp v

theorem isolated {H q : ℕ} {δ : ℝ} (hs : PrimeSet S) (P : SectionBasis B m d)
    (ct : Holds P H q δ) (τ : K →+* ℂ) (t : I → ℕ) (e : I → Fin P.R →₀ ℕ)
    (inj : Function.Injective fun j => (t j,e j)) (bounds : ∀ j, t j ≤ H ∧ (e j).degree ≤ q)
    (z : I → ℂ) (nz : z ≠ 0) (a : Aligned P.res t e) :
    let Z := auxiliary (genuine (cols P) (lowerCut H m) τ) t e z
    ∃ w ≤ ⌊Real.exp (upperCut H m δ)⌋₊/2, coeff w Z ≠ 0 ∧ m ∣ w ∧
      ∀ i < w+m, i ≠ w → coeff i Z = 0 := by
  let Z := auxiliary (genuine (cols P) (lowerCut H m) τ) t e z
  obtain ⟨k,l,v⟩ := ct τ t e inj bounds z nz
  have ex : ∃ n, coeff n Z ≠ 0 := ⟨k,v⟩
  let w := Nat.find ex
  have ne : coeff w Z ≠ 0 := Nat.find_spec ex
  have dv (n) (hn : coeff n Z ≠ 0) : m ∣ n :=
    multiple _ _ (gradeG hs P _ τ) t e z a n hn
  refine ⟨w,(Nat.find_min' ex (show coeff k Z ≠ 0 from v)).trans l,ne,dv w ne,?_⟩
  intro i hi ni
  by_contra b
  have lwi : w ≤ i := Nat.find_min' ex (show coeff i Z ≠ 0 from b)
  have f := Nat.le_of_dvd (show 0 < i-w by omega) (Nat.dvd_sub (dv i b) (dv w ne))
  omega
end I4Base.First
