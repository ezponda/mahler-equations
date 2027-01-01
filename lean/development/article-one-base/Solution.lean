import Mixed.RowTest
import Mixed.Shift
import Mixed.PrimeRemoval
import Mixed.Boundary
import Targets
import Mixed.Kernel
import Mixed.Carries

namespace Solution
open Mixed

theorem rectangle : Targets.Rectangle := by
  intro m n A r b
  refine ⟨extend r b, local_extend r b, edge_extend r b, ?_⟩
  intro f h e
  rw [← e]
  exact (extend_edge r f h).symm

theorem elimination : Targets.Elimination := by
  intro m n K c x y
  constructor
  · intro e t h
    exact sound c t h e
  · intro h
    have eq := h (normal c) (local_extend _ _)
    have hx := reduceExpr c x
    rw [eq] at hx
    exact hx.trans (reduceExpr c y).symm

theorem carry : Targets.Carry := by
  intro p N k l hp hn hz hu hd
  obtain ⟨c,hc⟩ := shiftExpansion p N l hu
  rw [hc] at hd
  have aux (r : Nat) (hr : r ≤ N+1) (hk : r ≤ k) : r*(p-1)+1 ≤ l.length := by
    have hdiv := Nat.dvd_trans (Nat.pow_dvd_pow p hk) hd
    have h := (Nat.dvd_add_iff_left (Nat.dvd_trans (Nat.pow_dvd_pow p hr)
      (Nat.dvd_mul_right (p^(N+1)) c))).mpr hdiv
    simpa using carryMass p hp r (l.map Prod.fst) hz h
  by_cases hk : k ≤ N+1
  · exact aux k hk (by omega)
  have := aux (N+1) (by omega) (by omega)
  have h := Nat.mul_le_mul_left (N+1) (show 1 ≤ p-1 by omega)
  omega

end Solution

open Mixed in
theorem Solution.kernel : Targets.Kernel := by
  intro m n K R inst a v c s h x
  constructor
  · exact kills h
  · intro hx
    have d := difference a v c (reduceExpr c x)
    rw [onNormal h, hx, show eval a v x - 0 = eval a v x by grind] at d
    exact d

open Mixed in
theorem Solution.boundary : Targets.Boundary := by
  intro R inst n a b h
  have ha := padded a (undoPow n (coeff a) a.length (by
    intro i hi
    have e := h i
    simp only [shift, if_pos hi] at e
    grind))
  constructor
  · intro x hx
    obtain ⟨i,hi,he⟩ := List.getElem_of_mem hx
    have e := ha i
    simpa [coeff, List.getElem?_eq_getElem hi, he] using e
  · apply reflectZero b
    intro i
    have e := h (i+a.length)
    rw [powZero n (coeff a) ha] at e
    simp only [shift, if_neg (by omega : ¬ i+a.length < a.length), Nat.add_sub_cancel] at e
    grind

open Mixed in
theorem Solution.removePrime : Targets.RemovePrime := by
  intro I p n hp hi _
  exact tally_remove I hp hi n n

open Mixed in
theorem Solution.scoreGap : Targets.ScoreGap := by
  intro rows centres shifts d G cut hi lo stable x y a b cx cy sa sb ne
  apply Classical.byContradiction
  intro hbad
  let h := y+b-(x+a)
  have hsmall : h.natAbs ≤ G := Nat.le_of_not_gt hbad
  have hn : h ≠ 0 := by unfold h; omega
  have hy := hi y cy
  have hx := lo x cx h hsmall hn
  have ey := stable y cy 0 (by simp) b sb
  simp only [Int.add_zero] at ey
  have ex := stable x cx h hsmall a sa
  have yy := score_bound rows y (y+b)
  have xx := score_bound rows (x+h+a) (x+h)
  rw [changes_swap rows (x+h+a) (x+h)] at xx
  have e : x+h+a = y+b := by unfold h; omega
  rw [e] at xx ex
  omega

theorem Solution.cofactorDeficit : Targets.CofactorDeficit := Mixed.deficit

open Mixed Lean.Grind in
theorem Solution.rowTest : Targets.RowTest := by
  intro R inst L w c hw
  constructor
  · intro h k hk
    have hh := observeAdd w c (fun _ => 0) (spike R k) 1
    rw [h] at hh
    grind
  · intro h f
    let cut (n i : Nat) := if i < n then f i else (0 : R)
    have aux (n : Nat) (hn : n ≤ L) :
        observe w (fromRow c (cut n)) = observe w (fromRow c (fun _ => 0)) := by
      induction n with
      | zero => simp [cut]
      | succ n ih =>
        have step : cut (n+1) = fun i => cut n i + f n * spike R n i := by
          funext i
          unfold cut spike
          split <;> split <;> split <;> grind
        rw [step, observeAdd, h n (by omega), ih (by omega)]
        grind
    exact (observeLocal w c f (cut L) L hw (by
      intro i hi
      simp [cut, hi])).trans (aux L (by omega))
