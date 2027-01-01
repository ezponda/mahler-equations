import ArticleOne.I4DispersaDecode
import ArticleOne.I4DispersaSeries
noncomputable section
namespace I4Dispersa
open Finset
open ArticleI MvPowerSeries
open scoped Classical
variable {S : Alphabet} {k ι : Type} [Field k] {N p n b J : ℕ} {U L : ℝ}

structure Scale (S : Alphabet) (N p n b J : ℕ) (U L : ℝ) where
  hs : PrimeSet S
  hp : 0 < p
  cap : Cutoff L N
  hb : b < p^n
  hj : 0 < J
  M : ℝ
  hm : 0 ≤ M
  hM : ∀ i, Real.log (primes S i) ≤ M
  low : (S.card : ℝ)*b*M < U
  start : (S.card : ℝ)*(↑(p^n : ℕ) : ℝ)*M ≤ U
  length : U + (↑(p^n : ℕ) : ℝ)*(J * ((S.card : ℝ)*b*M)) ≤ L

theorem Scale.bound (s : Scale S N p n b J U L) (a : S →₀ ℕ) (w : ℕ)
    (h : ∀ i, a i ≤ w) : weight (primes S) a ≤ (S.card : ℝ)*w*s.M := by
  calc
    _ ≤ ∑ _i : S, (w : ℝ)*s.M := sum_le_sum fun i _ =>
      (mul_le_mul_of_nonneg_left (s.hM i) (by positivity)).trans
        (mul_le_mul_of_nonneg_right (by exact_mod_cast h i) s.hm)
    _ = _ := by simp [mul_assoc]

theorem Scale.room (s : Scale S N p n b J U L) (r : S →₀ ℕ) (hr : ∀ i, r i < p^n) :
    ∃ y : ℝ, 0 ≤ y ∧ U ≤ weight (primes S) r + (↑(p^n : ℕ) : ℝ)*y ∧
      weight (primes S) r + (↑(p^n : ℕ) : ℝ)*(y+J*(Fintype.card S*(b : ℝ)*s.M)) ≤ L := by
  have pos : 0 < (↑(p^n : ℕ) : ℝ) := by exact_mod_cast pow_pos s.hp n
  have le := (s.bound r _ (fun i => (hr i).le)).trans s.start
  refine ⟨(U-weight (primes S) r)/(↑(p^n : ℕ) : ℝ),div_nonneg (sub_nonneg.mpr le) pos.le,?_,?_⟩
  · rw [mul_div_cancel₀ _ pos.ne']; linarith
  · rw [mul_add,mul_div_cancel₀ _ pos.ne',Fintype.card_coe]
    linarith [s.length]

structure Reduced (C : ι → MvPowerSeries S k) (b : ℕ) where
  D : MvPolynomial S k
  hd : D.coeff 0 = 1
  d : Box (D : MvPowerSeries S k) b
  num : ∀ lin : (ι → k) →ₗ[k] k, Box ((D : MvPowerSeries S k)*combo C lin) b
  free : ∀ lin : (ι → k) →ₗ[k] k, lin ≠ 0 → ¬ ∃ P : MvPolynomial S k, combo C lin = P

variable [ExpChar k p] {C : ι → MvPowerSeries S k}
theorem detects (s : Scale S N p n b J U L) (r : Reduced C b)
    (lin : (ι → k) →ₗ[k] k) (ne : lin ≠ 0) :
    ∃ i : Fin N, lin (cut C U i.val) ≠ 0 := by
  have gt (i : S) : 1 < primes S i := (s.hs i i.property).one_lt
  obtain ⟨x,hx,a,_,ha⟩ := window (primes S) (fun i => (gt i).le) s.hm s.hM p s.hp.ne' n
    r.D (combo C lin) (by rw [MvPolynomial.coeff_coe]; exact r.hd)
    r.d (r.num lin) (fun _ h => r.free lin ne (polyOfBound _ gt _ h)) J s.room
  obtain ⟨i,hi,_⟩ := mem_image.mp (fullImage s.hs C lin s.cap (x,a ⟨0,s.hj⟩)
    ⟨hx,ha ⟨0,s.hj⟩⟩)
  exact ⟨i,(mem_filter.mp hi).2⟩

theorem transfer (s : Scale S N p n b J U L) (r : Reduced C b)
    (lin : (ι → k) →ₗ[k] k) (B : Finset (Fin N)) (sub : B ⊆ omegaSet C U lin N)
    {T δ u v : ℝ} (width : v-u < (↑(p^n : ℕ) : ℝ)*δ)
    (lt : L ≤ (↑(p^n : ℕ) : ℝ)*T)
    (gap : ∀ a z, weight (primes S) a ≤ T → weight (primes S) z ≤ T → a ≠ z →
      δ ≤ |weight (primes S) a - weight (primes S) z|)
    (band : ∀ i ∈ B, u ≤ Real.log i.val ∧ Real.log i.val ≤ v) :
    J * B.card ≤ (omegaSet C U lin N).card := by
  let f (i : Fin N) := decode S (p^n) i.val
  have h := member s.hs (pow_pos s.hp n) C lin s.cap (U := U)
  have inj : Set.InjOn f (omegaSet C U lin N) := by
    intro x hx y hy e
    exact Fin.ext ((h x hx).2.symm.trans ((congrArg (encode S (p^n)) e).trans (h y hy).2))
  rw [← card_image_of_injOn inj,← card_image_of_injOn (inj.mono sub),mul_comm]
  have gt (i : S) : 1 < primes S i := (s.hs i i.property).one_lt
  apply ratio _ gt s.hm s.hM p s.hp.ne' n r.D (combo C lin) r.hd s.hb r.d (r.num lin)
    (fun a ha => (s.bound a b ha).trans_lt s.low) J s.room _ _ (fullImage s.hs C lin s.cap)
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact (h i (sub hi)).1
  · apply shortGap _ (fun i => (gt i).le) _ (pow_pos s.hp n) _ width gap
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨hx,e⟩ := h i (sub hi)
    have m := band i hi
    rw [← e,encode,logIndex s.hs] at m
    exact ⟨m.1,m.2,hx.2.2.1.trans lt⟩
end I4Dispersa
