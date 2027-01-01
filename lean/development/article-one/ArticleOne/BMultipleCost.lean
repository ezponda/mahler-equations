import ArticleOne.BRowCost
noncomputable section
namespace I6B
open ArticleI MvPolynomial
open scoped Classical
variable {I J : Type} [Fintype J] {α : K} {L : Lattice α} {G B D u : ℕ}

def weightCost (k G B : ℕ) := B*2 + rowCost k G B

theorem multiple_action (P : MvPolynomial I K) (A : I → J → K) (f : I → Polynomial K)
    (d : ℕ) (hd : d ≤ B) (hp : ∀ s, smallInt D (P.coeff s)) (pu : P.totalDegree ≤ u)
    (ba : ∀ i j, smallInt B ((d : K)*A i j)) (bf : ∀ i n, smallInt B ((d : K)*((f i).coeff n)))
    (deg : ∀ i, (f i).natDegree ≤ G) :
    Acts L (u*G) (P.support.card*(D*weightCost (Fintype.card J) G B ^ u))
      (multiple P A f d G u) := by
  let R := weightCost (Fintype.card J) G B
  have H : Acts L G R (C (Polynomial.C (d : K)*den G) : ZPoly J) := by
    rw [map_mul]
    have s : smallInt B (d : K) := ⟨d,by simp,by simpa using hd⟩
    exact ((Acts.const s).mul (Acts.den G)).mono (by simp) (Nat.le_add_right _ _)
  have W (i : I) : Acts L G R (rowPoly A f d G i) :=
    (row_action A f d ba bf deg i).mono le_rfl (Nat.le_add_left _ _)
  apply Acts.sum
  intro s hs
  have E : s.degree ≤ u := (le_totalDegree hs).trans pu
  rw [map_mul,map_pow]
  have h := Acts.prod s.support (fun i => rowPoly A f d G i ^ s i)
    (fun i => s i * G) (fun i => R ^ s i) (fun i _ => (W i).pow _)
  rw [← Finset.sum_mul,Finset.prod_pow_eq_pow_sum] at h
  have Z := ((Acts.const (hp s)).mul (H.pow (u-s.degree))).mul h
  rw [zero_add,← add_mul,show u-s.degree + ∑ i ∈ s.support, s i = u from Nat.sub_add_cancel E,
    mul_assoc D,← pow_add,show u-s.degree + ∑ i ∈ s.support, s i = u from Nat.sub_add_cancel E] at Z
  exact Z
end I6B
