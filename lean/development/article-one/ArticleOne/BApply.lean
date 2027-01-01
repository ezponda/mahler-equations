import ArticleOne.BGroup
noncomputable section
namespace I6B.Elim
open ArticleI PowerSeries
open scoped Classical
variable {S : Alphabet} {a r h d T k b D : ℕ}

def reindex (r k : ℕ) : Fin (L r (k+1)) ≃ Fin k × Fin r :=
  (splitIndex r (0 : Fin (k+1))).symm.trans
    ((Equiv.prodCongr (Equiv.refl _) (show {i : Fin (k+1) // i ≠ 0} ≃ Fin k from
      { toFun := fun i => i.val.pred i.property
        invFun := fun i => ⟨i.succ,Fin.succ_ne_zero _⟩
        left_inv := by intro i; apply Subtype.ext; simp
        right_inv := by intro i; simp })).trans (Equiv.prodComm _ _))

theorem ind_reindex {I J : Type} [Fintype I] [Fintype J] (e : J ≃ I)
    {w : I → ℕ → K} (p : Independent w) : Independent (w ∘ e) := by
  intro c hp j
  have E : (fun n => ∑ i, c (e.symm i) * w i n) = fun n => ∑ k, c k * (w ∘ e) k n := by
    funext n
    simpa using (e.sum_comp (fun i => c (e.symm i)*w i n)).symm
  have H := p (c ∘ e.symm) (by change Periodic (fun n => ∑ i, c (e.symm i) * w i n); rwa [E])
  simpa using H (e j)

theorem rotated_split (P : Table a r) (l : TableBound h d P) (pos : 0 < P.totalDegree)
    (hk : k+1 = 2*(a+r)) (z : K) (nz : z ≠ 0) (ht : 0 < T)
    (y : Fin a → PowerSeries K) (x : Fin r → PowerSeries K)
    (inc : ∀ j i, Low T ((rescale (z^j) (y i) - y i) * (1-X^T)))
    (A : Fin k × Fin r → Weight S T b D) (ind : Independent fun i => (A i).seq)
    (dif : ∀ j : Fin k, ∀ i, series A (j,i) = rescale (z^(j.val+1)) (x i) - x i) :
    let N := k+1
    let H := N*ell r N d*(h+d*T)
    ∃ (W : Fin (L r N) → Weight S T b D) (F : Common a) (G : Common (L r N)),
      Independent (fun i => (W i).seq) ∧ F ≠ 0 ∧ G ≠ 0 ∧
      Good H (N*ell r N d*d) F ∧ Good H (ell r N d) G ∧
      (tableEval P y x).order ≤ (applyCommon X y F).order + (applyCommon X (series W) G).order := by
  have hr : 0 < r := by
    by_contra! h0
    have H : P.totalDegree ≤ 0 := by
      apply Finset.sup_le
      intro s _
      have e : s = 0 := by ext i; have := i.isLt; omega
      simp [e]
    omega
  let U := fun (j : Fin (k+1)) i => rescale (z^j.val) (y i) - y i
  let R := fun (j : Fin (k+1)) i => rescale (z^j.val) (x i)
  let Q : Blocks a r (k+1) := fun j => turnTable h d T (z^j.val) (U j) P
  have H (j : Fin (k+1)) := turnTable_spec (pow_ne_zero j.val nz) (U j) y ht
    (inc j.val) (fun i => sub_add_cancel _ _) l x
  have deg : degrees Q (h+d*T) d := by
    refine ⟨?_,fun i => (H i).2.2.1⟩
    intro i
    change 0 < (turnTable _ _ _ _ _ P).totalDegree ∧ _
    have E : (Q i).totalDegree = P.totalDegree := (H i).2.1
    exact ⟨E.symm ▸ pos,E.le.trans l.1⟩
  obtain ⟨F,G,nf,ng,bf,bg,bd⟩ := split_order Q hr hk deg 0 y R (tableEval P y x).order
    (fun i => (H i).2.2.2.ge)
  let W := A ∘ reindex r k
  have E : diff 0 R = series W := by
    funext t
    let q := (splitIndex r (0 : Fin (k+1))).symm t
    let j := q.2.val.pred q.2.property
    change R q.2 q.1 - R 0 q.1 = series A (j,q.1)
    rw [dif]
    have ej : j.val+1 = q.2.val := congrArg Fin.val (Fin.succ_pred q.2.val q.2.property)
    simp [R,ej]
  rw [E] at bd
  exact ⟨W,F,G,ind_reindex (reindex r k) ind,nf,ng,bf,bg,bd⟩
end I6B.Elim
