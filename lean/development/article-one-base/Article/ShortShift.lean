import Article.RowLaw

/-! Dirichlet approximation and a near half-turn. The frequency test
uses the common integer denominator D, without division in a field. -/
namespace Offset
open Article.Phases Article.Density

theorem pigeon {M : Nat} (f : Nat → Nat) (h : ∀ i, f i < M) :
    ∃ i j : Nat, i ≤ M ∧ j < i ∧ f i = f j := by
  apply Classical.byContradiction
  intro hn
  have nodup : ((List.range (M+1)).map f).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ List.nodup_range
    intro i j hi hj ne eq
    have := List.mem_range.mp hi
    have := List.mem_range.mp hj
    rcases Nat.lt_or_gt_of_ne ne with a|a
    · exact hn ⟨j,i,by omega,a,eq.symm⟩
    · exact hn ⟨i,j,by omega,a,eq⟩
  have sub : (List.range (M+1)).map f ⊆ List.range M := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    exact List.mem_range.mpr (h i)
  have := nodup.length_le_of_subset sub
  simp at this; omega

theorem shortArc {M D : Nat} (hm : 0 < M) (hd : 0 < D) (v : Int) :
    ∃ n : Nat, 0 < n ∧ n ≤ M ∧ ∃ k e : Int, (n:Int)*v = k*D+e ∧ M*e.natAbs < D := by
  let r (i : Nat) := ((i:Int)*v % (D:Int)).toNat
  have lt (i) : r i < D := by
    have := Int.emod_lt_of_pos ((i:Int)*v) (by omega : (0:Int) < D)
    unfold r
    omega
  let f (i) := M*r i / D
  obtain ⟨i,j,hi,hj,he⟩ := pigeon f (fun i => (Nat.div_lt_iff_lt_mul hd).mpr
    (Nat.mul_lt_mul_of_pos_left (lt i) hm))
  let q (l : Nat) := (l:Int)*v / (D:Int)
  have eq (l : Nat) : (l:Int)*v = (r l:Int)+q l*D := by
    unfold r q
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega)),Int.mul_comm (_ / _)]
    exact (Int.emod_add_mul_ediv _ _).symm
  refine ⟨i-j,by omega,by omega,q i-q j,(r i:Int)-r j,?_,?_⟩
  · rw [Int.natCast_sub (by omega),Int.sub_mul,eq i,eq j,Int.sub_mul]
    omega
  · have eq' : (M:Int)*((r i:Int)-r j) = (M*r i : Nat) - ((M*r j : Nat):Int) := by
      rw [Int.mul_sub,Int.natCast_mul,Int.natCast_mul]
    have w := congrArg Int.natAbs eq'
    rw [Int.natAbs_mul,Int.natAbs_natCast] at w
    have a := Nat.div_add_mod (M*r i) D
    have b := Nat.div_add_mod (M*r j) D
    unfold f at he
    rw [he] at a
    have := Nat.mod_lt (M*r i) hd
    have := Nat.mod_lt (M*r j) hd
    omega

def Admissible (M D : Nat) (w : Int) :=
  ∀ h : Int, h ≠ 0 → h.natAbs ≤ M^3 → ∀ k : Int, D < M^40*(h*w-k*D).natAbs

theorem toHalf {D M : Nat} {n : Nat} {v k e : Int}
    (hn : n ≤ M) (eq : (n:Int)*v = k*D+e)
    (lo : D < M^40*e.natAbs) (hi : M*e.natAbs < D) :
    ∃ t R : Nat, t ≤ M^41 ∧ M*R ≤ 2*D ∧ nearHalf D (2*v) t R := by
  let a := e.natAbs
  have ha : 0 < a := by
    apply Classical.byContradiction; intro h
    have hz : e.natAbs = 0 := by omega
    rw [hz,Nat.mul_zero] at lo
    omega
  let j := D/(2*a)
  let r := D%(2*a)
  have small : j < M^40 := (Nat.div_lt_iff_lt_mul (by omega)).mpr
    (Nat.lt_of_lt_of_le lo (Nat.mul_le_mul_left _ (by omega)))
  have rem : r < 2*a := Nat.mod_lt D (by omega)
  have split : (2*a)*j+r = D := Nat.div_add_mod D (2*a)
  refine ⟨j*n,r,?_,?_,?_⟩
  · rw [Nat.pow_succ]
    exact Nat.mul_le_mul (Nat.le_of_lt small) hn
  · have := Nat.mul_le_mul_left M (Nat.le_of_lt rem)
    rw [Nat.mul_left_comm M 2] at this
    unfold a at this
    omega
  · have key : ((j*n:Nat):Int)*(2*v) = ((j:Int)*k)*(2*(D:Int))+2*(j:Int)*e := by
      rw [Int.natCast_mul,show (j:Int)*n*(2*v) = 2*j*((n:Int)*v) by ac_rfl,
        eq,Int.mul_add]
      congr 1
      ac_rfl
    have eqR : 2*(j:Int)*a+(r:Int) = D := by
      rw [show 2*(j:Int)*a = (((2*a)*j:Nat):Int) by simp only [Int.natCast_mul,
        show ((2:Nat):Int) = 2 by rfl] <;> ac_rfl,← Int.natCast_add,split]
    by_cases ep : 0 ≤ e
    · have h : (a:Int) = e := by omega
      rw [h] at eqR
      exact ⟨(j:Int)*k,-(r:Int),by omega,by omega⟩
    · have h : e = -(a:Int) := by omega
      rw [h,Int.mul_neg] at key
      refine ⟨(j:Int)*k-1,(r:Int),by omega,?_⟩
      rw [Int.sub_mul,Int.one_mul]
      omega

theorem shortShift {M D : Nat} {w h : Int} (hm : 0 < M) (hd : 0 < D)
    (ad : Admissible M D w) (nz : h ≠ 0) (hh : h.natAbs ≤ M^2) :
    ∃ t R : Nat, t ≤ M^41 ∧ M*R ≤ 2*D ∧ nearHalf D (2*(w*h)) t R := by
  obtain ⟨n,hp,hn,k,e,eq,hi⟩ := shortArc hm hd (w*h)
  have b : ((n:Int)*h).natAbs ≤ M^3 := by
    rw [Int.natAbs_mul,Int.natAbs_natCast,show M^3=M*M^2 by
      rw [Nat.pow_succ,Nat.mul_comm]]
    exact Nat.mul_le_mul hn hh
  have lo := ad ((n:Int)*h) (Int.mul_ne_zero (by omega) nz) b k
  rw [show (n:Int)*h*w=n*(w*h) by ac_rfl,eq,show k*(D:Int)+e-k*D=e by omega] at lo
  exact toHalf hn eq lo hi
end Offset

namespace Offset
open Article.Phases Article.Density

theorem distortion {D M t R A : Nat} (hm : 0 < M) (ht : t ≤ M^41) (hr : M*R ≤ 2*D)
    (h : 2*A ≤ M^44*(D+4*R)+t*(2*D)) :
    4*M*A ≤ (M+10)*(M^44*(2*D)) := by
  have tau : M*t ≤ M^44 := by
    rw [show M^44 = M*M^43 by rw [Nat.pow_succ,Nat.mul_comm]]
    exact Nat.mul_le_mul_left _ (Nat.le_trans ht (Nat.pow_le_pow_right hm (by decide)))
  have a := Nat.mul_le_mul_left (2*M) h
  have b := Nat.mul_le_mul_left (8*M^44) hr
  have c := Nat.mul_le_mul_right (4*D) tau
  rw [Nat.mul_add,Nat.mul_add,Nat.mul_add] at a
  rw [Nat.add_mul]
  calc
    _ = 2*M*(2*A) := by rw [show 4=2*2 by decide]; ac_rfl
    _ ≤ _ := a
    _ = M*(M^44*(2*D)) + 8*M^44*(M*R) + M*t*(4*D) := by
      rw [show 8=2*4 by decide,show 4=2*2 by decide]
      ac_rfl
    _ ≤ M*(M^44*(2*D)) + 8*M^44*(2*D) + M^44*(4*D) :=
      Nat.add_le_add (Nat.add_le_add_left b _) c
    _ = _ := by
      rw [Nat.add_assoc,show 10=8+2 by decide,Nat.add_mul 8, Nat.mul_assoc 8,
        show M^44*(4*D)=2*(M^44*(2*D)) by rw [show 4=2*2 by decide]; ac_rfl]

theorem rowBound {M : Nat} (r : Row) (hm : 0 < M) (hd : 0 < r.P*r.Q)
    (ad : Admissible M (r.P*r.Q) (r.A*r.Q)) (x h : Int) (nz : h ≠ 0) (hh : h.natAbs ≤ M^2)
    (a b : Bool) :
    4*M*count (draw r (M^44)) (fun s => s.vote x = a ∧ s.vote (x+h) = b)
      ≤ (M+10)*(draw r (M^44)).length := by
  obtain ⟨t,R,ht,hr,hs⟩ := shortShift hm hd ad nz hh
  rw [drawLength]
  exact distortion hm ht hr (drawPair r hd _ x h a b t R hs)
end Offset
