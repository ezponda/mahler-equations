import ArticleOne.BBitCost
noncomputable section
namespace I6B
open ArticleI MvPolynomial Elim
open scoped Classical
variable {I T : Type} [Fintype T] {k d H B a u L d₀ F D R : ℕ} {α : K}

def multCost (P : MvPolynomial I K) (D k L R u : ℕ) :=
  P.support.card*(D*weightCost k L R ^ u)

set_option maxHeartbeats 900000 in
theorem construct (ha : InDisc α) (Λ : Lattice α) (hc : Λ.cost ≤ 2^a)
    (hd : 0 < d₀) (hl : 0 < L)
    {P : MvPolynomial I K} (hp : P ≠ 0) (deg : P.totalDegree ≤ u)
    (bp : ∀ s, smallInt D (P.coeff s))
    (m : T → ℕ) (hm : ∀ t, 0 < m t)
    (A : T → I → Fin k → K) (li : ∀ t, LinearIndependent K (A t)) (f : T → I → Polynomial K)
    (hR : d₀ ≤ R) (ba : ∀ t i j, smallInt R ((d₀ : K)*A t i j))
    (bf : ∀ t i n, smallInt R ((d₀ : K)*((f t i).coeff n)))
    (df : ∀ t i, (f t i).natDegree ≤ L)
    (seq : I → ℕ → K) (v : Fin k → ℕ → K) (x : I → ℂ)
    (vx : Values (fun i => PowerSeries.mk (seq i)) α x) (rel : P.eval₂ embed x = 0)
    (rep : ∀ t i, Represents (PowerSeries.mk (fun n => liftSeq (m t) (seq i) n -
      ∑ j, A t i j * v j n)) (f t i) (den L))
    (pd : 0 < d) (le : u ≤ d) (wide : 2*F*Λ.e*(a+1)*u*k ≤ d)
    (pay : Fintype.card T < F*B) (small : ∀ t, B ≤ H/m t)
    (fit : ∀ t, u*L+(m t-1) ≤ H)
    (err : ∀ t, 2*F*Λ.e*overhead H (u*L+(m t-1)) (multCost P D k L R u) a*m t ≤ H) :
    ∃ z z' : Box k d H (2^B), encode z - encode z' ≠ 0 ∧
      ∀ t r, r^(m t) = α → ∀ y : Fin k → ℂ, Values (fun j => PowerSeries.mk (v j)) r y →
        (fiber r (encode z - encode z')).eval₂ embed y = 0 := by
  let G := fun t => u*L+(m t-1)
  let W := multCost P D k L R u
  let q := fun t => (Λ.b : K)^(H/m t-G t/m t)
  let C := fun t => 2^((a+1)*(H/m t))
  let bounds := fun t => outputBox Λ (m t) (G t) H (2^B*Λ.cost) (W*C t)
  have nq : ∀ t, q t ≠ 0 := fun _ => pow_ne_zero _ (Nat.cast_ne_zero.mpr Λ.pos.ne')
  apply auxiliary ha hd hl hp deg le m C hm A li f q nq seq v x vx rel rep Λ.w Λ.li bounds
  · intro z t s n
    have hu := encode_bound Λ z.1
    have act := multiple_action (L := Λ) P (A t) (f t) d₀ hR bp deg (ba t) (bf t) (df t)
    rw [Fintype.card_fin] at act
    have hv := act (co_bound Λ (z.2 t))
    exact output_mem Λ (hm t) ha.1 (fit t) (encode z.1) (multiple P (A t) (f t) d₀ L u) (encodeCo Λ.w (z.2 t)) hu.1 hv.1 hu.2 hv.2 s n
  apply lt_of_le_of_lt _ (strict_count d k u (a+1) Λ.e F H B m
    (fun t => overhead H (G t) W a) pd le wide err pay)
  apply Finset.prod_le_prod
  intro t _
  exact Nat.pow_le_pow_left (output_cost Λ (fit t) hc (small t)) _
end I6B
