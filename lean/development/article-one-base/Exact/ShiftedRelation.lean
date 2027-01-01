import Exact.Boxes

/-! Clear the translate of the fixed relation. Its complexity is paid
once per output coefficient, independently of the size of the cofactor. -/
noncomputable section
namespace ArticleI
open MvPolynomial
open scoped Classical
variable {ι : Type} {s : Constants} {m k : ℕ}

def translateBack (v : ι → K) := bind₁ (fun i => (X i - C (v i) : MvPolynomial ι K))

theorem shiftedRelation (R : MvPolynomial ι K) :
    ∃ (s : Constants) (u k : ℕ), ∀ (t : Constants), s ⊆ t → ∀ (m : ℕ) (D : K) (v : ι → K),
      Weight t m D → (∀ i, Weight t m (D*v i)) →
      ∃ P : MvPolynomial ι K, Within (u+1) P ∧ Prices t (k*(m+1)) P ∧
        translateBack v P = C (D^u)*R := by
  induction R using MvPolynomial.induction_on with
  | C x =>
    refine ⟨{x},0,1,fun t h m D v _ _ => ⟨C x,withinConst x,?_,?_⟩⟩
    · intro a
      rw [coeff_C]
      split
      · exact .raise (.atom _ (h (by simp))) (by omega)
      · exact .zero _
    · simp [translateBack]
  | add R S r s =>
    obtain ⟨a,u,k,f⟩ := r
    obtain ⟨b,w,l,g⟩ := s
    refine ⟨a ∪ b,u+w,k+l+u+w+1,?_⟩
    intro t h m D v hd hv
    obtain ⟨P,p,c,e⟩ := f t (Finset.Subset.trans Finset.subset_union_left h) m D v hd hv
    obtain ⟨Q,q,j,z⟩ := g t (Finset.Subset.trans Finset.subset_union_right h) m D v hd hv
    refine ⟨C (D^w)*P+C (D^u)*Q,withinAdd (withinRaise
      (withinMul (u:=0) (withinConst _) p) (by omega))
      (withinRaise (withinMul (u:=0) (withinConst _) q) (by omega)),?_,?_⟩
    · apply pricesRaise (pricesAdd (pricesRaise (pricesScale (weightPow hd w) c)
        (show _ ≤ (k+l+u+w)*(m+1) by nlinarith)) (pricesRaise (pricesScale
          (weightPow hd u) j) (by nlinarith)))
      nlinarith
    · rw [map_add,map_mul,map_mul,e,z,translateBack,bind₁_C_right,bind₁_C_right,pow_add,map_mul]
      ring
  | mul_X R i r =>
    obtain ⟨a,u,k,f⟩ := r
    refine ⟨a,u+1,k+1,?_⟩
    intro t h m D v hd hv
    obtain ⟨P,p,c,e⟩ := f t h m D v hd hv
    refine ⟨C D*(P*X i)+C (D*v i)*P,?_,?_,?_⟩
    · have h1 : Within (u+1+1) (P*X i) := by
        rw [mul_comm];exact withinMul (u:=1) (withinX _) p
      exact withinAdd (withinRaise (withinMul (u:=0) (withinConst _) h1) (by omega))
        (withinRaise (withinMul (u:=0) (withinConst _) p) (by omega))
    · have h1 : Prices t (k*(m+1)) (P*X i) := by
        intro a
        rw [coeff_mul_X']
        split
        · exact c _
        · exact .zero _
      exact pricesRaise (pricesAdd (pricesScale hd h1) (pricesScale (hv i) c)) (by nlinarith)
    · rw [map_add,map_mul,map_mul,map_mul,e,translateBack,bind₁_C_right,bind₁_C_right,
        bind₁_X_right,pow_succ,map_mul,map_mul]
      ring
end ArticleI
