import ArticleOne.I4DescensoRotationMasks
import Mathlib.Data.Fintype.Pigeonhole

namespace I4Descenso.PrintedRotation
open ArticleI ArticleI.Manuscript Finset
open scoped Classical
noncomputable section

/-- Eventual periodicity of powers in Z/eZ, with the initial segment kept
separate. No invertibility of p modulo e is required. -/
structure PeriodicTail (e p : ℕ) where
  start : ℕ
  period : ℕ
  pos : 0 < period
  same : (p : ZMod e)^(start+period) = (p : ZMod e)^start

theorem periodicTail (e p : ℕ) [NeZero e] : Nonempty (PeriodicTail e p) := by
  obtain ⟨i,j,hij,eq⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : ℕ => (p : ZMod e)^n)
  have st : min i j < max i j := by omega
  have he : (p : ZMod e)^(max i j) = (p : ZMod e)^(min i j) := by
    rcases le_total i j with h|h
    · simpa only [min_eq_left h,max_eq_right h] using eq.symm
    · simpa only [min_eq_right h,max_eq_left h] using eq
  refine ⟨⟨min i j,max i j-min i j,by omega,?_⟩⟩
  rwa [Nat.add_sub_of_le st.le]

def sectionIndex (start t : ℕ) (tp : 0 < t) (n : ℕ) : Fin (start+t) :=
  if h : n < start then ⟨n,by omega⟩ else
    ⟨start + (n-start)%t, Nat.add_lt_add_left (Nat.mod_lt _ tp) _⟩

theorem sectionIndex_small {start t : ℕ} (tp : 0 < t) {n : ℕ} (h : n < start) :
    (sectionIndex start t tp n).val = n := by simp [sectionIndex,h]

theorem sectionIndex_large {start t : ℕ} (tp : 0 < t) {n : ℕ} (h : start ≤ n) :
    (sectionIndex start t tp n).val = start+(n-start)%t := by
  simp [sectionIndex,not_lt_of_ge h]

theorem tagSmall {start t : ℕ} (tp : 0 < t) {r : Fin (start+t)}
    (small : r.val < start) (n : ℕ) :
    sectionIndex start t tp n = r ↔ n = r.val := by
  rw [← Fin.val_inj]
  by_cases hn : n < start
  · rw [sectionIndex_small tp hn]
  · rw [sectionIndex_large tp (by omega)]
    constructor <;> omega

theorem tagLarge {start t : ℕ} (tp : 0 < t) {r : Fin (start+t)}
    (large : start ≤ r.val) (n : ℕ) :
    sectionIndex start t tp n = r ↔ start ≤ n ∧ n % t = r.val % t := by
  rw [← Fin.val_inj]
  by_cases hn : start ≤ n
  · simp only [sectionIndex_large tp hn,hn,true_and]
    have subR : (r.val-start)%t = r.val-start :=
      Nat.mod_eq_of_lt (by have := r.isLt; omega)
    have hmod : (start+(n-start)%t) ≡ n [MOD t] := by
      exact ((Nat.mod_modEq (n-start) t).add_left start).trans
        (by rw [Nat.add_sub_of_le hn])
    constructor
    · intro eq
      rw [eq] at hmod
      exact hmod.symm
    · intro eq
      have e : (n-start) ≡ r.val-start [MOD t] := by
        apply Nat.ModEq.add_left_cancel' start
        rw [Nat.add_sub_of_le hn,Nat.add_sub_of_le large]
        exact eq
      rw [show (n-start)%t = (r.val-start)%t from e,subR,Nat.add_sub_of_le large]
  · rw [sectionIndex_small tp (by omega)]
    constructor <;> omega

theorem PeriodicTail.power (e p : ℕ) (d : PeriodicTail e p) (n : ℕ) :
    (p : ZMod e)^((sectionIndex d.start d.period d.pos n).val) = (p : ZMod e)^n := by
  by_cases small : n < d.start
  · rw [sectionIndex_small d.pos small]
  have large : d.start ≤ n := by omega
  rw [sectionIndex_large d.pos large]
  have step (r : ℕ) : (p : ZMod e)^(d.start+(r+d.period)) = (p : ZMod e)^(d.start+r) := by
    rw [show d.start+(r+d.period) = (d.start+d.period)+r by omega,pow_add,d.same,← pow_add]
  have many (r k : ℕ) :
      (p : ZMod e)^(d.start+(r+k*d.period)) = (p : ZMod e)^(d.start+r) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.succ_mul,show d.start+(r+(k*d.period+d.period)) =
        d.start+((r+k*d.period)+d.period) by omega,step,ih]
  have eq : d.start+((n-d.start)%d.period+((n-d.start)/d.period)*d.period) = n := by
    rw [mul_comm ((n-d.start)/d.period),Nat.mod_add_div,Nat.add_sub_of_le large]
  exact ((congrArg (fun m => (p : ZMod e)^m) eq).symm.trans (many _ _)).symm

variable {S : Alphabet}

theorem coordinateMask_regular (p : S) (start t : ℕ) (tp : 0 < t)
    (r : Fin (start+t)) {B : RowRing S} (reg : RegularOperator S B) :
    RegularOperator S (mask (fun a => sectionIndex start t tp (a p) = r) B) := by
  by_cases h : r.val < start
  · have eq : mask (fun a => sectionIndex start t tp (a p) = r) B =
        finiteSection p r.val B := by
      apply MvPowerSeries.ext
      intro a
      rw [coeffMask,finiteSection_coeff]
      simp only [tagSmall tp h]
    rw [eq]
    exact finiteSection_regular p r.val reg
  · have eq : mask (fun a => sectionIndex start t tp (a p) = r) B =
        mask (fun a => start ≤ a p ∧ a p % t = r.val % t) B := by
      apply MvPowerSeries.ext
      intro a
      simp only [coeffMask,tagLarge tp (by omega : start ≤ r.val)]
    rw [eq]
    exact tailResidue_regular p start tp r.val reg

abbrev Cell {e : ℕ} (table : ∀ p : S, PeriodicTail e p.val) :=
  ∀ p : S, Fin ((table p).start+(table p).period)

def cellOf {e : ℕ} (table : ∀ p : S, PeriodicTail e p.val) (a : S →₀ ℕ) : Cell table :=
  fun p => sectionIndex (table p).start (table p).period (table p).pos (a p)

def representative {e : ℕ} {table : ∀ p : S, PeriodicTail e p.val} (r : Cell table) : S →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun p => (r p).val)

theorem indexResidue {e : ℕ} (table : ∀ p : S, PeriodicTail e p.val)
    {r : Cell table} {a : S →₀ ℕ} (read : cellOf table a = r) :
    index S (representative r) ≡ index S a [MOD e] := by
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  unfold index
  push_cast
  apply prod_congr rfl
  intro p _
  have hp := (table p).power e p.val (a p)
  rw [← read]
  simpa [representative,cellOf] using hp

def cellMask {e : ℕ} (table : ∀ p : S, PeriodicTail e p.val) (r : Cell table) (B : RowRing S) :=
  mask (fun a => cellOf table a = r) B

theorem cellMask_regular {e : ℕ} (table : ∀ p : S, PeriodicTail e p.val)
    (r : Cell table) {B : RowRing S} (reg : RegularOperator S B) :
    RegularOperator S (cellMask table r B) := by
  let partialMask (s : Finset S) := mask (fun a => ∀ p ∈ s, cellOf table a p = r p) B
  have claims (s : Finset S) : RegularOperator S (partialMask s) := by
    induction s using Finset.induction_on with
    | empty =>
      have eq : partialMask ∅ = B := by
        apply MvPowerSeries.ext
        intro a
        simp [partialMask]
      exact eq.symm ▸ reg
    | @insert p s pn ih =>
      have eq : partialMask (insert p s) =
          mask (fun a => cellOf table a p = r p) (partialMask s) := by
        apply MvPowerSeries.ext
        intro a
        simp only [partialMask,coeffMask,Finset.forall_mem_insert]
        by_cases h : cellOf table a p = r p <;> simp [h]
      rw [eq]
      exact coordinateMask_regular p (table p).start (table p).period (table p).pos (r p) ih
  have eq : cellMask table r B = partialMask univ := by
    apply MvPowerSeries.ext
    intro a
    simp [cellMask,partialMask,funext_iff]
  rw [eq]
  exact claims univ

theorem cellMask_polynomial {e : ℕ} (table : ∀ p : S, PeriodicTail e p.val)
    (r : Cell table) (P : MvPolynomial S K) :
    ∃ Q : MvPolynomial S K, cellMask table r (P : RowRing S) = (Q : RowRing S) :=
  maskPolynomial _ _

end
end I4Descenso.PrintedRotation
