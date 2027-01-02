import MahlerEquations.ArticleI.ExternalInputs
import ArticleOne.I4DescensoCaps
import ArticleOne.I4DescensoBoxes
namespace I4Descenso
open ArticleI Finset Filter PowerSeries Layout
noncomputable section

theorem groupedExpansion [ExternalInput.Evertse] (S : Alphabet) (hs : PrimeSet S) (B D N : ℕ)
    (ρ C : ℝ) (hp : 0 < ρ) (hc : 1 ≤ C) (tiny : (2*(D:ℝ)+5)*ρ < 1/2) :
    ∀ᶠ Q : ℕ in atTop, ∀ {u w cut n i : ℕ} {L : Layout N B D} {F : Factors N},
      Local S L F Q u w cut ρ C → u*Q-w ≤ n → n ≤ u*Q+w → i ≤ n →
      coeff i (side F L.P) ≠ 0 → coeff (n-i) (side F L.M) ≠ 0 →
      Nonempty (Expansion (u*Q) w n i) := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (boxExpansion S hs B D N ρ C hp hc tiny)]
    with Q box
  intro u w cut n i L F loc lo hi hin p m
  obtain ⟨a,pa,ma,data⟩ := L.pair F hin hi loc.cp loc.cm p m
  obtain ⟨hd,total,plus⟩ := L.sums a (u*Q) n i hin pa ma
  have fac := L.factors F a Q u n loc.pos loc.up (fun k hk => (data k hk).1)
  have ss := Layout.sides loc lo hi a data
  exact box _ _ _ L.d cut (L.mult F a (u*Q) n u) (L.scale F Q) L.kind hd
    (by simp [signed]) (by exact_mod_cast Nat.le_mul_of_pos_left Q loc.up)
    (by simpa only [Int.cast_natCast] using loc.margin)
    (fun k hk => (fac k hk).1) (fun k hk => (fac k hk).2)
    (Layout.support loc a) (Layout.caps loc hp hc lo hi a data)
    (L.quotas a (u*Q) n) total plus ss.1 ss.2

/-- Finite expansion of products with repetitions labelled separately.
The output is the extracted series, before identifying its low part with
J₋(0) times the translated polynomial evaluated on the full input. -/
theorem signedProducts [ExternalInput.Evertse] (S : Alphabet) (hs : PrimeSet S) (B D N : ℕ)
    (ρ C : ℝ) (hp : 0 < ρ) (hc : 1 ≤ C) (tiny : (2*(D:ℝ)+5)*ρ < 1/2) :
    ∀ᶠ Q : ℕ in atTop, ∀ {u w cut : ℕ} {J : Type} [Fintype J]
      (L : J → Layout N B D) (F : J → Factors N) (c : J → ℚ),
      (∀ j, Local S (L j) (F j) Q u w cut ρ C) →
      Window (u*Q) w
        (fun n => coeff n (∑ j, c j • (side (F j) (L j).P * side (F j) (L j).M)))
        (fun h => coeff h (∑ j, (c j * coeff (u*Q) (side (F j) (L j).P)) • side (F j) (L j).M)) := by
  filter_upwards [groupedExpansion S hs B D N ρ C hp hc tiny] with Q step
  intro u w cut J inst L F c localData
  refine collect _ _ _ _ (fun j i => c j * coeff i (side (F j) (L j).P))
    (fun j i => coeff i (side (F j) (L j).M)) ?_ ?_ ?_
  · intro n
    rw [map_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [map_smul,smul_eq_mul,coeff_mul,Nat.sum_antidiagonal_eq_sum_range_succ_mk,mul_sum]
    simp only [mul_assoc]
  · intro h _
    simp only [map_sum,map_smul,smul_eq_mul]
  · intro n lo hi j i hin a b
    obtain ⟨e⟩ := step (localData j) lo hi hin (mul_ne_zero_iff.mp a).2 b
    exact e.center hin hi
end
end I4Descenso
