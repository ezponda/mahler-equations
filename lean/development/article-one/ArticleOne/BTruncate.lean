import ArticleOne.BPrimitive
noncomputable section
namespace I6B
open ArticleI
open scoped Classical
variable {S : Alphabet} {M b D : ℕ}

def part (a : Weight S M b D) (v : S → ℕ) (r : ℕ) :=
  if r = 0 then 0 else primitiveWeight a v r

theorem part_period (a : Weight S M b D) (v : S → ℕ) :
    HasPeriod (M * prodBase S) (part a v) := by
  intro n m hn hm eq
  simp only [part,hn.ne',hm.ne',ite_false]
  exact primitive_period a v n m hn hm eq

theorem part_eq (a : Weight S M b D) (hs : Bases S) (v : S → ℕ) (n : ℕ) :
    liftSeq (dil v) (part a v) n = if (ν n : S → ℕ) = v then a.seq n else 0 := by
  by_cases z : n = 0
  · simp [z,liftSeq,part,Weight.seq]
  by_cases h : (ν n : S → ℕ) = v
  · obtain ⟨r,p,pr,E⟩ := decompose_index hs (Nat.pos_of_ne_zero z)
    rw [h] at E
    rw [ite_eq_left h,E,liftSeq,ite_eq_left (dvd_mul_right _ _),
      Nat.mul_div_cancel_left _ (dil_pos hs _),part,ite_eq_right p.ne',primitive_read a hs v p pr]
  rw [ite_eq_right h,liftSeq]
  split
  · rename_i d
    obtain ⟨r,rfl⟩ := d
    have p := Nat.pos_of_mul_pos_left (Nat.pos_of_ne_zero z)
    rw [Nat.mul_div_cancel_left _ (dil_pos hs _),part,ite_eq_right p.ne',primitiveWeight]
    apply ite_eq_right
    intro pr
    apply h
    funext g
    simp [dil_shift hs _ p,(primitive_iff hs p).mp pr]
  rfl

def cube (S : Alphabet) (T : ℕ) : Finset (S → ℕ) :=
  Finset.univ.image (fun v : S → Fin T => fun i => (v i).val)

theorem cube_size (S : Alphabet) (T : ℕ) : (cube S T).card ≤ T^S.card := by
  apply Finset.card_image_le.trans
  simp

theorem cube_small {T : ℕ} {v : S → ℕ} (h : v ∈ cube S T) (i : S) : v i < T := by
  obtain ⟨w,_,rfl⟩ := Finset.mem_image.mp h
  exact (w i).isLt

def cutWeight (a : Weight S M b D) (T n : ℕ) :=
  ∑ v ∈ cube S T, liftSeq (dil v) (part a v) n

theorem cut_eq (a : Weight S M b D) (hs : Bases S) (T n : ℕ) :
    cutWeight a T n = if (ν n : S → ℕ) ∈ cube S T then a.seq n else 0 := by
  simp [cutWeight,part_eq a hs]

theorem cut_exact (a : Weight S M b D) (hs : Bases S) {T n : ℕ} (small : n < 2^T) :
    cutWeight a T n = a.seq n := by
  by_cases z : n = 0
  · simp [cut_eq a hs,z,Weight.seq]
  rw [cut_eq a hs]
  apply ite_eq_left
  have E (i : S) : ν n i < T := by
    have H := (Nat.pow_le_pow_left (hs.gt i) (ν n i)).trans
      (Nat.le_of_dvd (Nat.pos_of_ne_zero z) pow_padicValNat_dvd)
    exact lt_of_not_ge (fun bad => small.not_ge ((Nat.pow_le_pow_right (by decide : 0 < 2) bad).trans H))
  exact Finset.mem_image.mpr ⟨fun i => ⟨_,E i⟩,Finset.mem_univ _,rfl⟩
end I6B
