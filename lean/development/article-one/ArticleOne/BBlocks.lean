import ArticleOne.BBasis
noncomputable section
namespace I6B
open ArticleI PowerSeries
variable {S : Alphabet} {M b D : ℕ} {e : S → ℕ} {I : Type} [Fintype I]

theorem diff_series (a : Weight S M b D) (z : K) (j : ℕ) :
    rescale (z^j) (mk a.seq) - mk a.seq = mk (fun n => phase z j n * a.seq n) := by
  apply PowerSeries.ext
  intro n
  rw [map_sub,coeff_rescale,coeff_mk,coeff_mk,phase,pow_mul,sub_mul,one_mul]

theorem rotations (a : I → Weight S M b D) (hs : Bases S) (norm : Normal S M e)
    (g : S) (hm : 0 < M) (hb : 0 < b) (hi : Independent fun i => (a i).seq)
    (k : ℕ) :
    ∃ (y r l : ℕ) (z : K) (B : Module.Basis (Fin y ⊕ Fin r) K (I → K))
      (Y : Fin y → Weight {g.val} M b D)
      (A : Fin k × Fin r → Weight (S.erase g.val) (M*g.val^(b*(D+1)+l)) b D),
      let X := fun j => combine a hm hb (B (.inr j))
      let L := M*g.val^(b*(D+1)+l)
      y+r = Fintype.card I ∧ k+1 ≤ g.val^l ∧ g.val^l ≤ g.val*(k+1) ∧
      IsPrimitiveRoot z (g.val^(e g+(b*(D+1)+l))) ∧
      (∀ j, (Y j).seq = (combine a hm hb (B (.inl j))).seq) ∧
      Independent (fun i => (Y i).seq) ∧ Independent (fun i => (A i).seq) ∧
      (∀ j i, Low L ((rescale (z^j) (series Y i) - series Y i) * (1-PowerSeries.X^L))) ∧
      (∀ j : Fin k, ∀ i, series A (j,i) =
        rescale (z^(j.val+1)) (series X i) - series X i) := by
  obtain ⟨y,r,B,card,hY,hX⟩ := adapted a g hm hb
  obtain ⟨l,size,ub,z,root⟩ := chooseRoot g hs (e g) (b*(D+1)) k
  choose Y eq using fun i => one_rep _ hs norm g (hY i)
  obtain ⟨A,ind,E⟩ := smaller_copies _ hs norm g hm size root hX
  have iy := independent_change a hm hb hi (fun i => B (Sum.inl i))
    (B.linearIndependent.comp _ Sum.inl_injective)
  rw [← show (fun i => (Y i).seq) = _ from funext eq] at iy
  refine ⟨y,r,l,z,B,Y,A,card,size,ub,root,eq,iy,ind,?_,?_⟩
  · intro j i n hn
    unfold series
    rw [eq,diff_series]
    exact clear_period (rotate_period _ hs g (hY i) (dvd_mul_right _ _)
      (pow_div norm g _) root.pow_eq_one j) hn
  · intro j i
    unfold series
    rw [diff_series]
    exact congrArg PowerSeries.mk (congrFun E (j,i))
end I6B
