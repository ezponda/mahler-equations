import ArticleOne.BTransfer
noncomputable section
namespace I6B
open ArticleI MvPolynomial
open scoped Classical
variable {S T : Alphabet} {M b D : ℕ} {I : Type} [Fintype I] {α : K}

theorem insert_base (hs : Bases S) : ∃ T : Alphabet, S ⊆ T ∧ Bases T ∧ T.card = S.card+1 := by
  let G := prodBase S + 1
  have pos : 0 < prodBase S := Finset.prod_pos fun i _ => Nat.zero_lt_of_lt (hs.gt i)
  have cp (i : S) : Nat.Coprime i.val G :=
    (Nat.coprime_self_add_right.mpr (Nat.coprime_one_right (prodBase S))).of_dvd_left
      (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))
  have out : G ∉ S := by
    intro h
    have H : G.Coprime G := cp ⟨G,h⟩
    have : G = 1 := by simpa [Nat.Coprime] using H
    unfold G at this; omega
  refine ⟨insert G S,Finset.subset_insert _ _,⟨?_,?_⟩,Finset.card_insert_of_notMem out⟩
  · intro i
    rcases Finset.mem_insert.mp i.property with h | h
    · rw [h]; unfold G; omega
    exact hs.gt ⟨_,h⟩
  intro i j ne
  have neq : i.val ≠ j.val := fun e => ne (Subtype.ext e)
  rcases Finset.mem_insert.mp i.property with hi | hi <;>
    rcases Finset.mem_insert.mp j.property with hj | hj
  · exact False.elim (neq (hi.trans hj.symm))
  · rw [hi]; exact (cp ⟨_,hj⟩).symm
  · rw [hj]; exact cp ⟨_,hi⟩
  exact hs.cop (show (⟨_,hi⟩ : S) ≠ ⟨_,hj⟩ from fun h => neq (congrArg (fun x : S => x.val) h))

def Weight.enlarge (a : Weight S M b D) (sub : S ⊆ T) : Weight T M b D :=
  ⟨a.indexPos,a.maskPos,fun c τ => rename (Set.inclusion sub)
    (a.A c (fun i => τ (Set.inclusion sub i))),fun _ _ =>
      (totalDegree_rename_le _ _).trans (a.bound _ _)⟩

theorem Weight.enlarge_seq (a : Weight S M b D) (sub : S ⊆ T) :
    (a.enlarge sub).seq = a.seq := by
  funext n
  simp only [Weight.seq,enlarge,eval_rename]
  rfl

theorem independent_values (a : I → Weight S M b D) (hs : Bases S)
    (hm : 0 < M) (hb : 0 < b) (ind : Independent (fun i => (a i).seq))
    (ha : InDisc α) (x : I → ℂ) (vx : Values (series a) α x) : AlgebraicIndependent K x := by
  obtain ⟨T,st,ht,ct⟩ := insert_base hs
  obtain ⟨U,tu,hu,cu⟩ := insert_base ht
  obtain ⟨L,r,pl,dv,norm,_⟩ := normalize hu hm
  let v := fun i => ((a i).enlarge (st.trans tu)).refineMod pl
  have E (i : I) : (v i).seq = (a i).seq := by
    rw [show v i = _ from rfl,Weight.refine_seq _ pl dv,Weight.enlarge_seq]
  apply normalized_independent v hu (by omega) pl hb norm _ ha x
  · rw [show series v = series a by funext i; simp [series,E]]; exact vx
  simp only [E]; exact ind
end I6B
