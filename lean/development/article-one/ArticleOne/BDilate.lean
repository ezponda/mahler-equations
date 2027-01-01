import ArticleOne.BExtract
noncomputable section
namespace I6B
open ArticleI MvPolynomial
open scoped Classical
variable {S : Alphabet} {M b D : ℕ}

def backshift (P : MvPolynomial S K) (w : S → ℕ) : MvPolynomial S K :=
  ∑ d ∈ P.support, C (P.coeff d) * ∏ i ∈ d.support, (X i - C (w i : K)) ^ d i

theorem backshift_deg (P : MvPolynomial S K) (w : S → ℕ) :
    (backshift P w).totalDegree ≤ P.totalDegree := by
  apply totalDegree_finsetSum_le
  intro d hd
  apply (totalDegree_mul _ _).trans
  rw [totalDegree_C,zero_add]
  apply (totalDegree_finsetProd _ _).trans
  apply le_trans _ (le_totalDegree hd)
  apply Finset.sum_le_sum
  intro i _
  apply (totalDegree_pow _ _).trans
  exact (Nat.mul_le_mul_left (d i) (show (X i - C (w i : K)).totalDegree ≤ 1 from
    (totalDegree_sub _ _).trans (by rw [totalDegree_C,totalDegree_X]; decide))).trans (Nat.mul_one _).le

theorem backshift_eval (P : MvPolynomial S K) (w v : S → ℕ) :
    eval (fun i => ((w i + v i : ℕ) : K)) (backshift P w) =
    eval (fun i => (v i : K)) P := by
  rw [backshift,map_sum,eval_eq _ P]
  simp only [map_mul,eval_C,map_prod,map_pow,map_sub,eval_X,Nat.cast_add,add_sub_cancel_left]

def undo (hb : 0 < b) (w : ℕ) (r : Fin b) : Fin b :=
  let _ : Nonempty (Fin b) := ⟨⟨0,hb⟩⟩
  Function.invFun (fun i : Fin b => (w+i.val)%b) r.val

theorem undo_add (hb : 0 < b) (w v : ℕ) :
    undo hb w ⟨(w+v)%b,Nat.mod_lt _ hb⟩ = ⟨v%b,Nat.mod_lt _ hb⟩ := by
  let _ : Nonempty (Fin b) := ⟨⟨0,hb⟩⟩
  have inj : Function.Injective (fun i : Fin b => (w+i.val)%b) := by
    intro i j h
    have e : i.val ≡ j.val [MOD b] := Nat.ModEq.add_left_cancel' w h
    exact Fin.ext (by simpa [Nat.ModEq,Nat.mod_eq_of_lt i.isLt,Nat.mod_eq_of_lt j.isLt] using e)
  simpa [undo] using Function.leftInverse_invFun inj (⟨v%b,Nat.mod_lt _ hb⟩ : Fin b)

def Weight.dilate (a : Weight S M b D) (hs : Bases S) (w : S → ℕ) :
    Weight S (dil w*M) b D :=
  ⟨Nat.mul_pos (dil_pos hs w) a.indexPos,a.maskPos,fun c τ =>
    if dil w ∣ c.val then backshift
      (a.A ⟨(c.val/dil w)%M,Nat.mod_lt _ a.indexPos⟩
        (fun i => undo a.maskPos (w i) (τ i))) w else 0,
    by intro c τ; split
       · exact (backshift_deg _ _).trans (a.bound _ _)
       simp⟩

theorem Weight.dilate_seq (a : Weight S M b D) (hs : Bases S) (w : S → ℕ) :
    (a.dilate hs w).seq = liftSeq (dil w) a.seq := by
  funext n
  have hp := dil_pos hs w
  have R : n % (dil w*M) ≡ n [MOD dil w*M] := Nat.mod_modEq _ _
  have E := R.dvd_iff (dvd_mul_right _ _)
  by_cases d : dil w ∣ n
  · have F : (n % (dil w*M))/dil w ≡ n/dil w [MOD M] := by
      apply Nat.ModEq.mul_left_cancel' hp.ne'
      rwa [Nat.mul_div_cancel' (E.mpr d),Nat.mul_div_cancel' d]
    obtain ⟨m,rfl⟩ := d
    by_cases z : m = 0
    · simp [Weight.seq,liftSeq,z]
    have pm := Nat.pos_of_ne_zero z
    rw [Weight.at_pos _ (Nat.mul_pos hp pm),liftSeq,ite_eq_left (dvd_mul_right _ _),
      Nat.mul_div_cancel_left _ hp,a.at_pos pm]
    rw [Nat.mul_div_cancel_left _ hp] at F
    unfold read dilate
    simp only [E,dvd_mul_right,ite_true,dil_shift hs w pm,undo_add,backshift_eval]
    congr 2
    exact Fin.ext F
  have hn : n ≠ 0 := by rintro rfl; simp at d
  simp [Weight.seq,dilate,E,d,liftSeq,hn]
end I6B
