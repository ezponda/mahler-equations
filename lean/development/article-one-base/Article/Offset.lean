import Article.Density

/-! A uniform sample on the 2D midpoint cells of the square wave
positive on [0,1/2). This is a fixed rotation of the cosine sample.
D = P Q. No limit or independent-row estimate is assumed in the count. -/
namespace Offset
open Article.Phases Article.Density
open Classical

theorem intervalBound (N R : Nat) (c : Int) :
    count (List.range N) (fun i => ((i:Int)+c) % (N:Int) < (R:Int)) ≤ R := by
  let f (i : Nat) := (((i:Int)+c) % (N:Int)).toNat
  let p (i : Nat) := decide (((i:Int)+c) % (N:Int) < (R:Int))
  let xs := (List.range N).filter p
  have hn : (xs.map f).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ (List.nodup_range.filter p)
    intro a b ha hb ne eq
    have la := List.mem_range.mp (List.mem_filter.mp ha).1
    have lb := List.mem_range.mp (List.mem_filter.mp hb).1
    have h1 := Int.emod_nonneg ((a:Int)+c) (by omega : (N:Int) ≠ 0)
    have h2 := Int.emod_nonneg ((b:Int)+c) (by omega : (N:Int) ≠ 0)
    change f a = f b at eq
    unfold f at eq
    have same : ((a:Int)+c) % (N:Int) = ((b:Int)+c) % (N:Int) := by omega
    rw [Int.emod_eq_emod_iff_emod_sub_eq_zero,show (a:Int)+c-((b:Int)+c) = a-b by omega,
      ← Int.emod_eq_emod_iff_emod_sub_eq_zero, Int.emod_eq_of_lt (by omega) (by omega),
      Int.emod_eq_of_lt (by omega) (by omega)] at same
    exact ne (by omega)
  have sub : xs.map f ⊆ List.range R := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
    have h : ((i:Int)+c) % (N:Int) < (R:Int) := of_decide_eq_true (List.mem_filter.mp hi).2
    have t := List.mem_range.mp (List.mem_filter.mp hi).1
    have := Int.emod_nonneg ((i:Int)+c) (by omega : (N:Int) ≠ 0)
    apply List.mem_range.mpr
    unfold f
    omega
  have h := hn.length_le_of_subset sub
  rw [List.length_map,List.length_range] at h
  unfold count
  have hp : (fun i : Nat => @decide (((i:Int)+c) % (N:Int) < (R:Int)) (Classical.propDecidable _)) = p := by
    funext i
    unfold p
    congr 1
  rw [hp]
  exact h

def shifted (r : Row) (i : Nat) : Row :=
  { r with sign := fun a => decide (((i:Int)+2*a) % (2*((r.P:Int)*r.Q)) < (r.P:Int)*r.Q) }

theorem residueSafe (D y e k R : Int) (pos : 0 < D) (lo : -R ≤ e) (hi : e ≤ R)
    (a : 4*R ≤ (y+2*R) % (2*D)) (b : 4*R ≤ (y+2*R-D) % (2*D)) :
    (y+2*(k*D)+2*e) % (2*D) < D ↔ y % (2*D) < D := by
  let s := (y+2*R) % (2*D)
  have sl : s < 2*D := Int.emod_lt_of_pos _ (by omega)
  change 4*R ≤ s at a
  have bs : s < D ∨ D+4*R ≤ s := by
    by_cases h : s < D
    · exact Or.inl h
    · have he : (y+2*R-D) % (2*D) = s-D := by
        change ((y+2*R)+(-D)) % (2*D) = s + (-D)
        rw [← Int.emod_add_emod]
        exact Int.emod_eq_of_lt (show 0 ≤ s + -D by omega) (show s + -D < 2*D by omega)
      omega
  have he (j : Int) (jl : -R ≤ j) (jh : j ≤ R) :
      (y+2*j) % (2*D) = s+(2*j-2*R) := by
    rw [show y+2*j=y+2*R+(2*j-2*R) by omega,← Int.emod_add_emod]
    exact Int.emod_eq_of_lt (show 0 ≤ s+(2*j-2*R) by omega)
      (show s+(2*j-2*R) < 2*D by omega)
  have h0 := he 0 (by omega) (by omega)
  simp only [Int.mul_zero,Int.add_zero] at h0
  have hk : 2*(k*D) = k*(2*D) := by ac_rfl
  rw [hk, show y+k*(2*D)+2*e=y+2*e+k*(2*D) by omega,
    Int.add_mul_emod_self_right,he e lo hi,h0]
  omega

theorem offsetLoss (r : Row) (x : Int) (R : Nat) (pos : 0 < r.P * r.Q) :
    count (List.range (2*(r.P*r.Q))) (fun i => ¬ Safe (shifted r i) x R)
      ≤ 8*R := by
  let D : Int := (r.P:Int)*r.Q
  let c : Int := 2*(r.rate*x)+2*(R:Int)
  let N := 2*(r.P*r.Q)
  let bad (t : Int) (i : Nat) := ((i:Int)+t) % (N:Int) < ((4*R:Nat):Int)
  have ub := unionBound (List.range N) (fun i => ¬ Safe (shifted r i) x R)
    (bad c) (bad (c-D))
  have cov : ∀ i, ¬ Safe (shifted r i) x R → bad c i ∨ bad (c-D) i := by
    intro i h
    apply Classical.byContradiction
    intro hn
    have a := Int.le_of_not_gt (fun hl => hn (Or.inl hl) : ¬ bad c i)
    have b := Int.le_of_not_gt (fun hl => hn (Or.inr hl) : ¬ bad (c-D) i)
    have cast : (N:Int) = 2*D := by simp [N,D]
    simp only [cast,Int.natCast_mul] at a b
    apply h
    intro k e he
    have pd : 0 < D := by simpa [D] using (Int.ofNat_lt.mpr pos)
    have H := residueSafe D ((i:Int)+2*(r.rate*x)) e k R pd (by omega) (by omega)
      (by rw [show (i:Int)+2*(r.rate*x)+2*(R:Int) = i+c by unfold c; omega]; exact a)
      (by rw [show (i:Int)+2*(r.rate*x)+2*(R:Int)-D = i+(c-D) by unfold c; omega]; exact b)
    have eq : (i:Int)+2*(r.rate*x+k*(r.P:Int)*r.Q+e) =
        (i:Int)+2*(r.rate*x)+2*(k*D)+2*e := by unfold D; rw [Int.mul_assoc k]; omega
    change decide (((i:Int)+2*(r.rate*x+k*(r.P:Int)*r.Q+e)) % (2*D) < D) =
      decide (((i:Int)+2*(r.rate*x)) % (2*D) < D)
    simp only [eq,H]
  have z := Nat.le_trans (ub cov)
    (Nat.add_le_add (intervalBound N (4*R) c) (intervalBound N (4*R) (c-D)))
  exact Nat.le_trans z (by omega)

end Offset
