import Article.Multipliers

/-! A finite substitute for Fourier averaging. A short translation of
the multiplier almost complements the second sign at a fixed displacement.
The offset is first recentered at the first observation. -/
namespace Offset
open Article.Phases Article.Density
open Classical

def wave (D : Nat) (i : Int) : Bool := decide (i % (2*(D:Int)) < (D:Int))

theorem halfTurn {D : Nat} (hd : 0 < D) (y : Int) :
    wave D (y+D) = !(wave D y) := by
  let s := y % (2*(D:Int))
  have hz : 0 ≤ s := Int.emod_nonneg _ (by omega)
  have hl : s < 2*(D:Int) := Int.emod_lt_of_pos _ (by omega)
  unfold wave
  rw [← Int.emod_add_emod]
  change decide ((s+D) % (2*(D:Int)) < (D:Int)) = !(decide (s < (D:Int)))
  by_cases h : s < D
  · rw [Int.emod_eq_of_lt (by omega) (by omega)]
    simp [h,show ¬s+(D:Int)<D by omega]
  · have eq : (s+D) % (2*(D:Int)) = s-D := by
      rw [show s+D=s-D+1*(2*(D:Int)) by omega,Int.add_mul_emod_self_right,
        Int.emod_eq_of_lt (by omega) (by omega)]
    simp [h,eq,show s-(D:Int)<D by omega]

theorem fair {D : Nat} (hd : 0 < D) (c : Int) (a : Bool) :
    count (List.range (2*D)) (fun i => wave D (i+c) = a) = D := by
  have up (b : Bool) : count (List.range (2*D)) (fun i => wave D (i+c) = b) ≤ D := by
    cases b with
    | true =>
      simpa only [wave,decide_eq_true_eq,Int.natCast_mul,show ((2:Nat):Int) = 2 by rfl] using
        intervalBound (2*D) D c
    | false =>
      have t := intervalBound (2*D) D (c+D)
      have e : (fun i : Nat => wave D (i+c) = false) =
          (fun i : Nat => wave D (i+(c+D)) = true) := by
        funext i
        rw [← Int.add_assoc,halfTurn hd]
        simp
      rw [e]
      simpa only [wave,decide_eq_true_eq,Int.natCast_mul,show ((2:Nat):Int) = 2 by rfl] using t
  have all := unionBound (List.range (2*D)) (fun _ => True) (fun i => wave D (i+c) = a)
    (fun i => wave D (i+c) = !a) (by intro i _; cases a <;> cases wave D (i+c) <;> simp)
  have len : count (List.range (2*D)) (fun _ => True) = 2*D := by
    unfold count
    rw [List.filter_eq_self.mpr (by simp),List.length_range]
  rw [len] at all
  have := up a
  have := up (!a)
  omega

def rotation (N : Nat) (c : Int) (i : Nat) := (((i:Int)+c) % (N:Int)).toNat

theorem rotationPerm {N : Nat} (hn : 0 < N) (c : Int) :
    ((List.range N).map (rotation N c)).Perm (List.range N) := by
  have small (d : Int) (i : Nat) : rotation N d i < N := by
    have := Int.emod_lt_of_pos ((i:Int)+d) (show (0:Int) < N by omega)
    unfold rotation
    omega
  have inv (d : Int) (i : Nat) (hi : i < N) :
      rotation N (-d) (rotation N d i) = i := by
    unfold rotation
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega)),Int.emod_add_emod,
      Int.add_neg_cancel_right,Int.emod_eq_of_lt (by omega) (by omega),Int.toNat_natCast]
  have nodup : ((List.range N).map (rotation N c)).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ List.nodup_range
    intro i j hi hj ne eq
    apply ne
    rw [← inv c i (List.mem_range.mp hi),← inv c j (List.mem_range.mp hj),eq]
  apply (List.perm_ext_iff_of_nodup nodup List.nodup_range).mpr
  intro i
  rw [List.mem_map,List.mem_range]
  constructor
  · rintro ⟨j,_,rfl⟩
    exact small _ _
  · intro hi
    exact ⟨_,List.mem_range.mpr (small (-c) i),by simpa using inv (-c) i hi⟩

noncomputable def joint (D : Nat) (a b : Bool) (x y : Int) :=
  count (List.range (2*D)) (fun i => wave D (i+x) = a ∧ wave D (i+y) = b)

theorem recenter {D : Nat} (hd : 0 < D) (a b : Bool) (x y : Int) :
    joint D a b x y = joint D a b 0 (y-x) := by
  let f := fun i : Nat => wave D (i+0) = a ∧ wave D (i+(y-x)) = b
  have perm (l k : List Nat) (p : Nat → Prop) (h : l.Perm k) : count l p = count k p :=
    (h.filter (fun i => @decide (p i) (Classical.propDecidable _))).length_eq
  have e := perm _ _ f (rotationPerm (by omega : 0 < 2*D) x)
  rw [countMap] at e
  have eq (i : Nat) (c : Int) :
      wave D ((rotation (2*D) x i : Int)+c) = wave D (i+x+c) := by
    unfold rotation wave
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega)),Int.natCast_mul,show ((2:Nat):Int) = 2 by rfl,
      Int.emod_add_emod]
  simp only [f,eq,show ∀ i : Nat, (i:Int)+x+(y-x)=i+y by intro; omega] at e
  simpa only [joint,Int.add_zero] using e

theorem perturb {D R : Nat} (hd : 0 < D) (y e : Int) (he : e.natAbs ≤ R)
    (lo : 2*(R:Int) ≤ (y+R) % (2*(D:Int)))
    (hi : 2*(R:Int) ≤ (y+R-D) % (2*(D:Int))) : wave D (y+e) = wave D y := by
  let s := (y+R) % (2*(D:Int))
  have hl : s < 2*(D:Int) := Int.emod_lt_of_pos _ (by omega)
  change 2*(R:Int) ≤ s at lo
  have sep : s < D ∨ D+2*(R:Int) ≤ s := by
    by_cases h : s < D
    · exact Or.inl h
    · have eq : (y+R-D) % (2*(D:Int)) = s-D := by
        change ((y+R)+(-(D:Int))) % (2*(D:Int)) = s + -(D:Int)
        rw [← Int.emod_add_emod]
        exact Int.emod_eq_of_lt (by omega) (by omega)
      omega
  have eq (j : Int) (hj : j.natAbs ≤ R) :
      (y+j) % (2*(D:Int)) = s+(j-R) := by
    rw [show y+j=y+R+(j-R) by omega,← Int.emod_add_emod]
    exact Int.emod_eq_of_lt (by omega) (by omega)
  have e0 := eq 0 (by simp)
  rw [Int.add_zero] at e0
  unfold wave
  rw [eq e he,e0]
  have iff : s+(e-R) < D ↔ s+(0-R) < D := by omega
  simp only [iff]

theorem overlap {D R : Nat} (hd : 0 < D) (x y k e : Int)
    (he : e.natAbs ≤ R) (shift : y = x+D+e+k*(2*(D:Int))) (b : Bool) :
    count (List.range (2*D)) (fun i => wave D (i+x) = b ∧ wave D (i+y) = b) ≤ 4*R := by
  let loss (c : Int) (i : Nat) := (i+c) % (2*(D:Int)) < 2*(R:Int)
  have bound (c : Int) : count (List.range (2*D)) (loss c) ≤ 2*R := by
    simpa only [loss,Int.natCast_mul,show ((2:Nat):Int) = 2 by rfl] using intervalBound (2*D) (2*R) c
  apply Nat.le_trans (unionBound _ _ (loss (x+R)) (loss (x+R-D)) _)
  · have := bound (x+R)
    have := bound (x+R-D)
    omega
  · intro i h
    apply Classical.byContradiction
    intro hn
    simp only [loss,not_or,Int.not_lt] at hn
    have ep := perturb hd (i+x) e he (by rw [Int.add_assoc]; exact hn.1)
      (by rw [show (i:Int)+x+R-D=i+(x+R-D) by omega];exact hn.2)
    have eq : wave D (i+y) = !(wave D (i+x)) := by
      rw [shift,show (i:Int)+(x+D+e+k*(2*(D:Int))) = i+x+e+D+k*(2*(D:Int)) by omega]
      have add (a : Int) : wave D (a+k*(2*(D:Int))) = wave D a := by
        unfold wave
        rw [Int.add_mul_emod_self_right]
      rw [add,halfTurn hd,ep]
    rw [h.1,h.2] at eq
    cases b <;> contradiction

theorem twoCounts {X : Type} (xs : List X) (p q a b : X → Prop)
    (h : ∀ i, p i ∨ q i → a i) (k : ∀ i, p i → q i → b i) :
    count xs p + count xs q ≤ count xs a + count xs b := by
  induction xs with
  | nil => simp [count]
  | cons i l ih =>
    simp only [countCons]
    specialize h i
    specialize k i
    split <;> split <;> split <;> split <;> grind

theorem jointShift {D R : Nat} (hd : 0 < D) (a b : Bool) (x y k e : Int)
    (he : e.natAbs ≤ R) (hs : y = x+D+e+k*(2*(D:Int))) :
    joint D a b 0 x + joint D a b 0 y ≤ D+4*R := by
  apply Nat.le_trans (twoCounts (List.range (2*D)) _ _ (fun i => wave D (i+0) = a)
    (fun i => wave D (i+x) = b ∧ wave D (i+y) = b) (by grind) (by grind))
  rw [fair hd]
  exact Nat.add_le_add_left (overlap hd x y k e he hs b) _
end Offset
