import ArticleOne.I4DescensoWindow
namespace I4Descenso
open ArticleI ArticleI.Manuscript Finset PowerSeries
noncomputable section

def W (P : Polynomial ℤ) (H : ℕ) : PS :=
  mk fun n => if H ∣ n then (P.coeff (n/H) : ℚ) else 0
def periodic (s k : ℕ) (u : ℕ → ℚ) : PS :=
  mk fun n => if s ∣ n then ((n/s:ℕ):ℚ)^k * (if n/s = 0 then 0 else u (n/s)) else 0

theorem Wsupport {P : Polynomial ℤ} {H n : ℕ} (h : coeff n (W P H) ≠ 0) :
    H ∣ n ∧ n ≤ P.natDegree*H := by
  rw [W,coeff_mk] at h
  split at h
  · next hd =>
    have hn : P.coeff (n/H) ≠ 0 := by exact_mod_cast h
    exact ⟨hd,(Nat.div_mul_cancel hd).symm.le.trans
      (Nat.mul_le_mul_right _ (Polynomial.le_natDegree_of_ne_zero hn))⟩
  · contradiction

theorem periodicSupport {s k n : ℕ} {u : ℕ → ℚ} (h : coeff n (periodic s k u) ≠ 0) :
    s ∣ n ∧ n ≠ 0 := by
  rw [periodic,coeff_mk] at h
  split at h
  · next hd => exact ⟨hd,by rintro rfl; simp at h⟩
  · contradiction

theorem castW (P : Polynomial ℤ) (H : ℕ) (hp : 0 < H) :
    PowerSeries.map (algebraMap ℚ K) (W P H) = (boxPolynomial P H : Series) := by
  apply PowerSeries.ext
  intro n
  rw [coeff_map,W,coeff_mk,Polynomial.coeff_coe,boxPolynomial,Polynomial.coeff_expand hp]
  split <;> simp [Polynomial.coeff_map]

theorem castPeriodic (s k : ℕ) (u : ℕ → ℚ) :
    PowerSeries.map (algebraMap ℚ K) (periodic s k u) =
      V s (euler k (mk fun n => if n = 0 then 0 else algebraMap ℚ K (u n))) := by
  apply PowerSeries.ext
  intro n
  rw [coeff_map,periodic,coeff_mk,V,coeff_mk]
  split <;> simp only [coeffEuler,eulerLet,coeff_mk,map_mul,map_pow,map_natCast,map_zero,apply_ite]
  split_ifs <;> rfl

theorem crtClear (S : Alphabet) (hs : PrimeSet S) (budget N : ℕ) :
    ∃ B : ℕ, ∀ H : ℕ, 0 < H → ∃ P : Polynomial ℤ,
      0 < P.coeff 0 ∧ P.natDegree ≤ (∏ p ∈ S, p^(N+1))*(budget+1) ∧ filterMass P ≤ B ∧
      (∀ e ∈ P.support, e ≠ 0 → ∀ p ∈ S,
        e * (H / p^H.factorization p) ≡ 1 [MOD p^(N+1)]) ∧
      ∀ {I : Type} (A : Finset I) (f s k : I → ℕ) (u : I → ℕ → ℚ),
      (∀ i ∈ A, 0 < s i) → (∀ i ∈ A, f i * s i ∣ H) →
      (∀ i ∈ A, ∀ n : ℕ, u i (n+f i) = u i n) →
      (∑ i ∈ A, (k i+1)) ≤ budget →
      ∀ n, coeff n (W P H * ∏ i ∈ A, periodic (s i) (k i) (u i)) ≠ 0 →
        n ≤ H * P.natDegree := by
  obtain ⟨B,h⟩ := boxFilter budget N S hs
  refine ⟨B,?_⟩
  intro H hp
  obtain ⟨P,p0,div,deg,mass,crt⟩ := h H hp
  refine ⟨P,p0,deg,mass,crt,?_⟩
  intro I A f s k u pos divides per cap n nz
  obtain ⟨R,fact,degree⟩ := boxPolynomialFactor P H budget hp p0.ne' div
  obtain ⟨Q,bound,e⟩ := clearPeriodicPosition A H budget hp R f s k
    (fun i n => algebraMap ℚ K (u i n)) pos divides
    (fun i hi n => congrArg _ (per i hi n)) cap
  have mapped := (map_ne_zero_iff (algebraMap ℚ K) (algebraMap ℚ K).injective).mpr nz
  rw [← coeff_map,map_mul,map_prod,castW P H hp,fact] at mapped
  simp only [castPeriodic] at mapped
  rw [e,Polynomial.coeff_coe] at mapped
  exact (Polynomial.le_natDegree_of_ne_zero mapped).trans (bound.trans_eq degree)

end
end I4Descenso
