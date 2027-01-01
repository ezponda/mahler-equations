import ArticleOne.BScale
noncomputable section
namespace I6B
open ArticleI MvPolynomial Elim
open scoped Classical
variable {I T : Type} [Fintype T] {k u L d₀ F D R N : ℕ} {α : K}

def zSize (Λ : Lattice α) (F N B L u W : ℕ) :=
  scale (bits Λ.cost) F Λ.e N B L u W ^ 6

def ySize (Λ : Lattice α) (F u k : ℕ) :=
  1+u+2*F*Λ.e*(bits Λ.cost+1)*u*k

theorem effective (ha : InDisc α) (Λ : Lattice α) (pf : 0 < F)
    (hd : 0 < d₀) (hl : 0 < L)
    {P : MvPolynomial I K} (hp : P ≠ 0) (deg : P.totalDegree ≤ u)
    (bp : ∀ s, smallInt D (P.coeff s))
    (m : T → ℕ) (hm : ∀ t, 0 < m t) (mn : ∀ t, m t ≤ N)
    (A : T → I → Fin k → K) (li : ∀ t, LinearIndependent K (A t)) (f : T → I → Polynomial K)
    (hR : d₀ ≤ R) (ba : ∀ t i j, smallInt R ((d₀ : K)*A t i j))
    (bf : ∀ t i n, smallInt R ((d₀ : K)*((f t i).coeff n)))
    (df : ∀ t i, (f t i).natDegree ≤ L)
    (seq : I → ℕ → K) (v : Fin k → ℕ → K) (x : I → ℂ)
    (vx : Values (fun i => PowerSeries.mk (seq i)) α x) (rel : P.eval₂ embed x = 0)
    (rep : ∀ t i, Represents (PowerSeries.mk (fun n => liftSeq (m t) (seq i) n -
      ∑ j, A t i j * v j n)) (f t i) (den L)) :
    let B := Fintype.card T / F + 1
    let H := zSize Λ F N B L u (multCost P D k L R u)
    let d := ySize Λ F u k
    ∃ U : ZPoly (Fin k), U ≠ 0 ∧ U.totalDegree ≤ d ∧
      (∀ s, (U.coeff s).natDegree ≤ H) ∧ (∀ s n, smallInt (2^B) ((U.coeff s).coeff n)) ∧
      ∀ t r, r^(m t) = α → ∀ y : Fin k → ℂ, Values (fun j => PowerSeries.mk (v j)) r y →
        (fiber r U).eval₂ embed y = 0 := by
  intro B H d
  have pay : Fintype.card T < F*B := by
    unfold B
    exact Nat.lt_mul_div_succ _ pf
  have fit (t : T) := scale_fit (a := bits Λ.cost) (F := F) (e := Λ.e) (B := B)
    (L := L) (u := u) (W := multCost P D k L R u) (hm t) (mn t)
  obtain ⟨z,w,ne,zeros⟩ := construct (d := d) (H := H) ha Λ (bits_le _) hd hl hp deg bp
    m hm A li f hR ba bf df seq v x vx rel rep (by unfold d ySize; omega)
    (by unfold d ySize; omega) (by unfold d ySize; omega) pay
    (fun t => (fit t).1) (fun t => (fit t).2.1) (fun t => (fit t).2.2)
  refine ⟨_,ne,(totalDegree_sub _ _).trans (max_le (pol_degree _).1 (pol_degree _).1),
    ?_,encode_integer z w,zeros⟩
  intro s
  rw [AddMonoidAlgebra.coeff_sub,Finsupp.sub_apply]
  exact (Polynomial.natDegree_sub_le _ _).trans (max_le ((pol_degree _).2 s) ((pol_degree _).2 s))
end I6B
