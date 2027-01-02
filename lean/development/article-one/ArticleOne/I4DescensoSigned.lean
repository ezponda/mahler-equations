import MahlerEquations.ArticleI.ExternalInputs
import ArticleOne.I4DescensoCatalogue
import ArticleOne.I4DescensoLow
namespace I4Descenso
open ArticleI Finset PowerSeries Layout Filter
noncomputable section
variable {N B D budget R : ℕ} {S : Alphabet}

def Fits (cat : Catalogue S budget R) (F : Factors N) (s : Slots N) (U : ℕ) :=
  ∀ j, U ≤ F.limit j ∨ Nonempty (Fibre cat F s j) ∨
      s.filter (fun k => F.group k = j) = ∅ ∨
      (∃ k, s.filter (fun k => F.group k = j) = {k} ∧
        (∀ d, coeff d (F.f k) ≠ 0 → d = F.r k) ∧ F.r k ≤ F.limit j)

/-- Input after selecting the dilation of each copy. No requirement
on the support of a convolution, only geometry and single factors. -/
structure Assigned (cat : Catalogue S budget R) (L : Layout N B D) (F : Factors N)
    (Q u w cut : ℕ) (ρ C : ℝ) : Prop where
  pos : 0 < Q
  up : 0 < u
  base : Q.primeFactors ⊆ S
  smooth : ∀ k ∈ L.P ∪ L.M, (F.r k).primeFactors ⊆ S
  center : (u:ℝ) ≤ C*(Q:ℝ)^ρ
  offset : (w:ℝ) ≤ C*(Q:ℝ)^ρ
  gap : w ≤ cut
  margin : (cut:ℝ) ≤ (Q:ℝ)^((1:ℝ)/2+ρ)
  large : ∀ k ∈ L.P, w < F.r k
  small : ∀ k ∈ L.M, F.limit (F.group k) ≤ cut
  degree : ((∏ p ∈ S, p^(R+1))*(budget+1) : ℕ) ≤ C
  boxes : ∀ k ∈ L.boxes, w < F.r k ∧ F.f k = W (cat.P (F.r k)) (F.r k)
  seed : ∀ k ∈ (L.P ∪ L.M) \ L.boxes,
    (↑(F.limit (F.group k)):ℝ) ≤ C*(Q:ℝ)^(2*ρ)*F.r k ∨
    (↑(u*Q+w):ℝ) ≤ C*(Q:ℝ)^(2*ρ)*F.r k ∨
    (∀ j, coeff j (F.f k) ≠ 0 → j = F.r k)
  cp : Fits cat F L.P (u*Q+w)
  cm : Fits cat F L.M (u*Q+w)

variable {cat : Catalogue S budget R} {L : Layout N B D} {F : Factors N}
    {Q u w cut : ℕ} {ρ C : ℝ}

theorem Assigned.localData (h : Assigned cat L F Q u w cut ρ C) :
    Local S L F Q u w cut ρ C := by
  refine ⟨h.pos,h.up,h.base,h.smooth,h.center,h.offset,h.gap,h.margin,h.large,h.small,
    ?_,?_,clearSide cat _ _ _ h.cp,clearSide cat _ _ _ h.cm⟩
  · intro k hk j nz
    obtain ⟨pos,eq⟩ := h.boxes k hk
    rw [eq] at nz
    have d := (cat.good _ (Nat.zero_lt_of_lt pos)).2.1
    have le := (Wsupport nz).2.trans (Nat.mul_le_mul_right _ d)
    exact (Nat.cast_le.mpr le).trans (by rw [Nat.cast_mul]; exact mul_le_mul_of_nonneg_right h.degree (by positivity))
  · intro k hk
    rcases h.seed k hk with a|a|a
    · exact Or.inl ((Nat.cast_le.mpr (min_le_left _ _)).trans a)
    · exact Or.inl ((Nat.cast_le.mpr (min_le_right _ _)).trans a)
    · exact Or.inr a

def restored (L : Layout N B D) (F : Factors N) (extra : Fin N → PS) (k : Fin N) : PS :=
  if k ∈ L.boxes then PowerSeries.C (coeff 0 (F.f k)) else F.f k + extra k

theorem signedlemma [ExternalInput.Evertse] (S : Alphabet) (hs : PrimeSet S) (B D N : ℕ)
    (ρ C : ℝ) (hp : 0 < ρ) (hc : 1 ≤ C) (tiny : (2*(D:ℝ)+5)*ρ < 1/2)
    (cat : Catalogue S budget R) :
    ∀ᶠ Q : ℕ in atTop, ∀ {u w cut : ℕ} {J : Type} [Fintype J]
      (L : J → Layout N B D) (F : J → Factors N) (c : J → ℚ) (extra : J → Fin N → PS),
      (∀ j, Assigned cat (L j) (F j) Q u w cut ρ C) →
      (∀ j k, k ∈ (L j).M → k ∉ (L j).boxes → ∀ n, coeff n (extra j k) ≠ 0 → w < n) →
      Window (u*Q) w
        (fun n => coeff n (∑ j, c j • (side (F j) (L j).P * side (F j) (L j).M)))
        (fun h => coeff h (∑ j, (c j * coeff (u*Q) (side (F j) (L j).P)) •
          (∏ k ∈ (L j).M, restored (L j) (F j) (extra j) k))) := by
  filter_upwards [signedProducts S hs B D N ρ C hp hc tiny] with Q step
  intro u w cut J inst L F c extra data high
  refine Low.replace L F c _ ?_ (step L F c fun j => (data j).localData)
  intro j k hk
  unfold restored
  split
  · next box =>
    apply Low.constant
    intro n nz ne
    exact ((data j).boxes k box).1.trans_le
      (Nat.le_of_dvd (Nat.pos_of_ne_zero ne) ((F j).divides k n nz))
  · next notbox => exact Low.addHigh _ _ (high j k hk notbox)

end
end I4Descenso
