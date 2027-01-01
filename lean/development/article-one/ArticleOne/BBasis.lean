import ArticleOne.BCopies
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
noncomputable section
namespace I6B
open ArticleI
variable {S : Alphabet} {M b D : ℕ} {I J : Type} [Fintype I] [Fintype J]

def commonSpace (a : I → Weight S M b D) (g : S) : Submodule K (I → K) where
  carrier := {c | ∀ n m, 0 < n → 0 < m → n ≡ m [MOD M] → ν n g = ν m g →
    (∑ i, c i * (a i).seq n) = ∑ i, c i * (a i).seq m}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy n m hn hm q v
    simp only [Pi.add_apply,add_mul,Finset.sum_add_distrib,hx n m hn hm q v,hy n m hn hm q v]
  smul_mem' := by
    intro t x hx n m hn hm q v
    simp only [Pi.smul_apply,smul_eq_mul,mul_assoc,← Finset.mul_sum,hx n m hn hm q v]

theorem recombine (a : I → Weight S M b D) (hm : 0 < M) (hb : 0 < b)
    (u : J → I → K) (c : J → K) (n : ℕ) :
    (∑ j, c j * (combine a hm hb (u j)).seq n) =
    ∑ i, (∑ j, c j • u j : I → K) i * (a i).seq n := by
  simp only [combine_seq,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,
    Finset.sum_mul,mul_assoc]
  rw [Finset.sum_comm]

theorem independent_change (a : I → Weight S M b D) (hm : 0 < M) (hb : 0 < b)
    (hi : Independent fun i => (a i).seq) (u : J → I → K) (hu : LinearIndependent K u) :
    Independent (fun j => (combine a hm hb (u j)).seq) := by
  intro c p
  apply Fintype.linearIndependent_iff.mp hu c
  funext i
  apply hi _ _ i
  simpa only [recombine] using p

theorem adapted (a : I → Weight S M b D) (g : S) (hm : 0 < M) (hb : 0 < b) :
    ∃ (y r : ℕ) (B : Module.Basis (Fin y ⊕ Fin r) K (I → K)),
      y+r = Fintype.card I ∧
      (∀ j, Depends (combine a hm hb (B (.inl j))) g) ∧
      Complement (fun j => combine a hm hb (B (.inr j))) g := by
  classical
  let U := commonSpace a g
  obtain ⟨V,hV⟩ := U.exists_isCompl
  let Y := Module.finBasis K U
  let X := Module.finBasis K V
  let E := Submodule.prodEquivOfIsCompl U V hV
  let B := (Y.prod X).map E
  have y (i) : B (.inl i) = (Y i).val := by
    change E ((Y.prod X) (.inl i)) = _
    rw [Module.Basis.prod_apply]
    change (Y i).val + 0 = _
    rw [add_zero]
  have x (i) : B (.inr i) = (X i).val := by
    change E ((Y.prod X) (.inr i)) = _
    rw [Module.Basis.prod_apply]
    change 0 + (X i).val = _
    rw [zero_add]
  refine ⟨_,_,B,by simpa only [Module.finrank_prod,Module.finrank_pi] using E.finrank_eq,?_,?_⟩
  · intro j n m hn hm' q v
    rw [combine_seq,combine_seq,y]
    exact (Y j).property n m hn hm' q v
  intro c h
  let w := ∑ j, c j • B (.inr j)
  have wU : w ∈ U := by
    intro n m hn hm' q v
    simpa only [recombine] using h n m hn hm' q v
  have wV : w ∈ V := V.sum_mem fun j _ => V.smul_mem _ (by rw [x]; exact (X j).property)
  have w0 : w = 0 := (Submodule.disjoint_def.mp hV.disjoint) w wU wV
  apply Fintype.linearIndependent_iff.mp X.linearIndependent
  apply Subtype.ext
  simpa only [w,x,Submodule.coe_sum,Submodule.coe_smul,Submodule.coe_zero] using w0

theorem chooseRoot (g : S) (hs : Bases S) (e B k : ℕ) :
    ∃ l : ℕ, k+1 ≤ g.val^l ∧ g.val^l ≤ g.val*(k+1) ∧
      ∃ z : K, IsPrimitiveRoot z (g.val^(e+(B+l))) := by
  let l := Nat.clog g.val (k+1)
  have p := hs.gt g
  have gp : 0 < g.val := by omega
  refine ⟨l,Nat.le_pow_clog p _,?_,?_⟩
  · have le : l ≤ Nat.log g.val (k+1)+1 :=
      (Nat.clog_le_iff_le_pow p).mpr (Nat.lt_pow_succ_log_self p _).le
    apply (Nat.pow_le_pow_right gp le).trans
    rw [pow_succ']
    exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ (by omega))
  · have : NeZero g.val := ⟨gp.ne'⟩
    have : NeZero ((g.val^(e+(B+l)) : ℕ) : K) := ⟨Nat.cast_ne_zero.mpr (pow_ne_zero _ gp.ne')⟩
    let _ : IsAlgClosed K := (IsAlgClosed.algebraicClosure_eq_bot_iff K ℂ).mp
      (algebraicClosure.algebraicClosure_eq_bot ℚ ℂ)
    exact HasEnoughRootsOfUnity.exists_primitiveRoot K _
end I6B
