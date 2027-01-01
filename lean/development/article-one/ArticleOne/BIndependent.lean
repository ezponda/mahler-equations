import ArticleOne.BImpossible
noncomputable section
namespace I6B
open ArticleI
open scoped Classical
variable {S : Alphabet} {M b D : ℕ} {e : S → ℕ} {I : Type} [Fintype I] {α : K}

theorem uniform_nat (f : I → ℝ) : ∃ n : ℕ, ∀ i, f i < n := by
  obtain ⟨r,h⟩ := (Set.finite_range f).bddAbove
  obtain ⟨n,hn⟩ := exists_nat_gt r
  exact ⟨n,fun i => (h (Set.mem_range_self i)).trans_lt hn⟩

set_option maxHeartbeats 600000 in
theorem integral_independent (a : I → Weight S M b D) (hs : Bases S) (many : 2 ≤ S.card)
    (hm : 0 < M) (hb : 0 < b) (norm : Normal S M e) (ind : Independent (fun i => (a i).seq))
    (int : ∀ i, Integral (a i)) (ha : InDisc α)
    (x : I → ℂ) (vx : Values (series a) α x) : AlgebraicIndependent K x := by
  by_contra dep
  obtain ⟨P,ne,rel⟩ := integer_relation x dep
  let Q := MvPolynomial.map (Int.castRingHom K) P
  have hp : Q ≠ 0 := (MvPolynomial.map_injective _ (Int.cast_injective (α := K))).ne ne
    |>.trans_eq (map_zero _)
  let U := ∑ s ∈ P.support, (P.coeff s).natAbs
  have bp (s) : smallInt U (Q.coeff s) := by
    refine ⟨P.coeff s,by simp [Q,MvPolynomial.coeff_map],?_⟩
    by_cases h : s ∈ P.support
    · exact Finset.single_le_sum (f := fun s => (P.coeff s).natAbs) (fun _ _ => Nat.zero_le _) h
    have z : P.coeff s = 0 := Classical.byContradiction fun ne => h (MvPolynomial.mem_support_iff.mpr ne)
    simp [z]
  obtain ⟨l,pl,_,t,_,_,pm,h⟩ := simultaneous_period hs hm hb norm D
  have p (i : I) : Periodic (chain D l (a i).seq t) := ⟨_,pm,h _⟩
  let c := factor D l t
  obtain ⟨Λ⟩ := lattice_exists α
  obtain ⟨F,pf,pay⟩ := choose_F _ (cost_pos ha)
  obtain ⟨Z,hZ⟩ := exists_nat_gt (1/(radiusCost α/2))
  have large := ((div_lt_iff₀ (_root_.half_pos (cost_pos ha))).mp hZ).le
  obtain ⟨C,hC⟩ := uniform_nat (fun i => (a i).massBound)
  obtain ⟨A,hA⟩ := uniform_nat (fun i => avgFactor (a i))
  let N := fun n : ℕ => prodBase S ^ (n+2)
  let J := fun n => (inner S (N n)).card
  let L := fun n => modulus S M (c*N n)
  choose k card low using fun n => forced a hs hm hb norm ind int
    (C := C) (fun i => (hC i).le) (A := (A : ℝ)) (fun i => (hA i).le) pl t p ha Λ pf hp bp x vx rel Z large (N n)
  obtain ⟨g⟩ := (show Nonempty S from Fintype.card_pos_iff.mp (by simpa using
    (show 0 < S.card by omega)))
  have n' : Exponential N := Exponential.geom _
  have j' : Exponential J := n'.mono (fun n => (Finset.card_filter_le _ _).trans_eq (Finset.card_range _))
  have r := (Exponential.const c).mul n'
  have ls := modulus_size hs M r
  have pk := narrow.band S g hs c (Fintype.card I) n' card
  have ph := test_size Λ F M b D C U Q n' j' r ls pk.modest
  obtain ⟨a₀,up⟩ := bill_size S b D Z A pf (by omega : 1 ≤ S.card-1) pk
    (pk.y Λ F Q.totalDegree) ph ls n' J
  apply impossible (J := J) (r := S.card-1) (cost_pos ha) pf pay _ a₀
    (fun n => (low n).trans (up n))
  intro n
  rw [Nat.sub_add_cancel (by omega : 1 ≤ S.card)]
  exact inner_lower hs g (n+2)
end I6B
