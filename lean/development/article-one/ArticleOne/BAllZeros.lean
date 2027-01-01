import ArticleOne.BBandData
noncomputable section
namespace I6B
open ArticleI MvPolynomial Elim
open scoped Classical
variable {S : Alphabet} {M b D l C F U : ℕ} {e : S → ℕ} {I : Type} [Fintype I] {α : K}

def testHeight (Λ : Lattice α) (F N J M b D C R L k : ℕ) (P : MvPolynomial I K) (U : ℕ) :=
  zSize Λ F N (J/F+1) L P.totalDegree
    (multCost P U k L (commonHeight M b D C R L k) P.totalDegree)

def testSeries {k : ℕ} (v : Fin k → Weight S M b D) (P : ZPoly (Fin k)) :=
  MvPolynomial.eval (series v) (MvPolynomial.map includeZ P)

set_option maxHeartbeats 600000 in
theorem all_zeros (a : I → Weight S M b D) (hs : Bases S) (hm : 0 < M) (hb : 0 < b)
    (norm : Normal S M e) (ind : Independent (fun i => (a i).seq))
    (int : ∀ i, Integral (a i)) (mass : ∀ i, (a i).massBound ≤ C)
    (hl : 0 < l) (t : List S) (p : ∀ i, Periodic (chain D l (a i).seq t))
    (ha : InDisc α) (Λ : Lattice α) (pf : 0 < F)
    {P : MvPolynomial I K} (hp : P ≠ 0) (bp : ∀ s, smallInt U (P.coeff s))
    (x : I → ℂ) (vx : Values (series a) α x) (rel : P.eval₂ embed x = 0) (N : ℕ) :
    let R := factor D l t*N
    let L := modulus S M R
    let J := (inner S N).card
    ∃ (k : ℕ) (v : Fin k → Weight S L b D) (Q : ZPoly (Fin k)),
      let d := ySize Λ F P.totalDegree k
      let H := testHeight Λ F N J M b D C R L k P U
      k ≤ Fintype.card I * (band S N (factor D l t)).card ∧
      (∀ j, ∃ i, ∃ r ∈ band S N (factor D l t), (v j).seq = liftSeq r (a i).seq) ∧
      Q ≠ 0 ∧ Q.totalDegree ≤ d ∧ (∀ s, (Q.coeff s).natDegree ≤ H) ∧
      (∀ s n, smallInt (2^(J/F+1)) ((Q.coeff s).coeff n)) ∧
      (1 + (testSeries v Q).order ≤
        (↑((H+1)*2^((contactPoly S).eval (k+d+b*(D+1)+Nat.log 2 (2*L)))) : ℕ∞)) ∧
      ∀ m ∈ inner S N, ∀ r : K, r^m = α → ∀ y : Fin k → ℂ, Values (series v) r y →
        (fiber r Q).eval₂ embed y = 0 := by
  intro R L J
  obtain ⟨k,v,d₀,card,li,src,hd,bd,h⟩ := band_data a hs hm hb norm ind int mass hl t p N
  choose A f la ba bf df rep using h
  have pos : 0 < L := Nat.mul_pos (dil_pos hs _) hm
  have pm (m : ↥(inner S N)) : 0 < m.val := by
    obtain ⟨w,hw⟩ := (Finset.mem_filter.mp m.property).2
    exact hw ▸ dil_pos hs w
  have mn (m : ↥(inner S N)) : m.val ≤ N :=
    (Finset.mem_range.mp (Finset.mem_filter.mp m.property).1).le
  obtain ⟨Q,ne,deg,z,c,zeros⟩ := effective ha Λ pf hd pos hp le_rfl bp
    (fun m : ↥(inner S N) => m.val) pm mn A la f bd ba bf df (fun i => (a i).seq) (fun j => (v j).seq)
    x vx rel rep
  simp only [Fintype.card_coe] at z c
  have order := contact13B hs pos hb v li Q ne z deg
  rw [Fintype.card_fin] at order
  refine ⟨k,v,Q,card,src,ne,deg,?_,?_,?_,?_⟩
  · exact z
  · exact c
  · exact order
  · exact fun m h => zeros ⟨m,h⟩
end I6B
