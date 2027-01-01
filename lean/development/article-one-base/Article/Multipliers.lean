import Article.Product

/-! Integer budgets and pushforward of the independent multiplier sample.
Repetitions remain distinct draws. -/
namespace Offset
open Article.Phases Article.Density Mixed

def withMultiplier (r : Row) (u : Nat) : Row := {r with u := u}

def trials (us : List Nat) : Sample → List Sample
  | [] => [[]]
  | r :: rs => us.flatMap fun u => (trials us rs).map fun ts => withMultiplier r u :: ts

theorem trialNonempty (us : List Nat) (hu : us ≠ []) (rs : Sample) :
    trials us rs ≠ [] := by
  induction rs with
  | nil => simp [trials]
  | cons r rs ih =>
    cases us with
    | nil => contradiction
    | cons u us => simp [trials,ih]

theorem trialData {us : List Nat} {U B p q C b : Nat}
    (hu : ∀ u ∈ us, u ≤ U) {rs : Sample} (hs : Spaced p q C b U rs)
    (hb : ∀ r ∈ rs, B ≤ r.P*r.Q) (ts : Sample) (ht : ts ∈ trials us rs) :
    ts.length = rs.length ∧ (∀ r ∈ ts, B ≤ r.P*r.Q) ∧ Spaced p q C b U ts ∧
    ∀ x : Row, (∀ r ∈ rs, x.P*r.Q*C < b) → ∀ r ∈ ts, x.P*r.Q*C < b := by
  induction rs generalizing ts with
  | nil =>
    simp [trials] at ht
    subst ts
    simp [Spaced]
  | cons r rs ih =>
    rw [trials] at ht
    obtain ⟨u,hmu,ht⟩ := List.mem_flatMap.mp ht
    obtain ⟨vs,hv,rfl⟩ := List.mem_map.mp ht
    obtain ⟨hh,hp⟩ := hs
    obtain ⟨hc,hs⟩ := List.pairwise_cons.mp hp
    obtain ⟨hl,hd,⟨he,hf⟩,hg⟩ := ih ⟨fun s h => hh s (by simp [h]),hs⟩
      (fun s h => hb s (by simp [h])) vs hv
    refine ⟨by simp [hl],?_,⟨?_,List.pairwise_cons.mpr ⟨hg r hc,hf⟩⟩,?_⟩
    · intro s h
      rcases List.mem_cons.mp h with rfl|h
      · exact hb r (by simp)
      · exact hd s h
    · intro s h
      rcases List.mem_cons.mp h with rfl|h
      · have d := hh r (by simp)
        exact ⟨d.1,d.2.1,by simpa [withMultiplier] using hu u hmu⟩
      · exact he s h
    · intro x hx s h
      rcases List.mem_cons.mp h with rfl|h
      · exact hx r (by simp)
      · exact hg x (fun y hy => hx y (by simp [hy])) s h

theorem spacingSample {U p q C b : Nat} {rs ts : Sample}
    (hs : Spaced p q C b U rs) (ht : ts ∈ sample rs) :
    Spaced p q C b U ts ∧
    ∀ x : Row, (∀ r ∈ rs, x.P*r.Q*C < b) → ∀ r ∈ ts, x.P*r.Q*C < b := by
  induction rs generalizing ts with
  | nil =>
    simp [sample] at ht
    subst ts
    simp [Spaced]
  | cons r rs ih =>
    rw [sample,cross] at ht
    obtain ⟨i,_,ht⟩ := List.mem_flatMap.mp ht
    obtain ⟨vs,hv,rfl⟩ := List.mem_map.mp ht
    obtain ⟨hh,hp⟩ := hs
    obtain ⟨hc,hs⟩ := List.pairwise_cons.mp hp
    obtain ⟨⟨he,hf⟩,hg⟩ := ih ⟨fun s h => hh s (by simp [h]),hs⟩ hv
    refine ⟨⟨?_,List.pairwise_cons.mpr ⟨hg r hc,hf⟩⟩,?_⟩
    · intro s h
      rcases List.mem_cons.mp h with rfl|h
      · exact hh r (by simp)
      · exact he s h
    · intro x hx s h
      rcases List.mem_cons.mp h with rfl|h
      · exact hx r (by simp)
      · exact hg x (fun y hy => hx y (by simp [hy])) s h

theorem marginBudget {M J d n L B : Nat} (hm : 0 < M) (hn : n ≤ M)
    (hc : 12000*d*J ≤ M) (hl : M^100 * L ≤ J*B) :
    1000*M^2*((2*M^2+1)*(n*(4*(d*(M^44*L))))) ≤ 9*B := by
  have pos := Nat.pow_pos (n := 2) hm
  have st : 2*M^2+1 ≤ 3*M^2 := by omega
  calc
    _ ≤ 1000*M^2*((3*M^2)*(M*(4*(d*(M^44*L))))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul st (Nat.mul_le_mul_right _ hn))
    _ = 12000*d*(M^49*L) := by
      rw [show 12000 = 1000*3*4 by decide,show M^49 = M^2*M^2*M*M^44 by
        rw [← Nat.pow_add,← Nat.pow_succ,← Nat.pow_add]]
      ac_rfl
    _ ≤ 9*B := by
      apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (n := 51) hm)
      calc
        _ = 12000*d*(M^100*L) := by
          rw [show M^100 = M^51*M^49 from Nat.pow_add M 51 49]
          ac_rfl
        _ ≤ 12000*d*(J*B) := Nat.mul_le_mul_left _ hl
        _ ≤ M*B := by rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ hc
        _ ≤ M^51*(9*B) := Nat.mul_le_mul
          (by simpa using Nat.pow_le_pow_right hm (by decide : 1 ≤ 51)) (by omega)

theorem scaledGap {p q C b L M d J B : Nat} {z : Int}
    (pp : 0 < p) (qq : 0 < q) (hm : 0 < M)
    (rs : Sample) (us : List Nat) (xs hs : List Int)
    (present : us ≠ []) (bound : ∀ u ∈ us, u ≤ M^44)
    (distinct : xs.Nodup) (len : hs.length = 2*M^2)
    (cover : ∀ h : Int, h.natAbs ≤ M^2 → h ≠ 0 → h ∈ hs)
    (bp : 0 < B) (big : ∀ r ∈ rs, B ≤ r.P*r.Q)
    (hn : rs.length ≤ M) (hc : 12000*d*J ≤ M) (hl : M^100 * L ≤ J*B)
    (spacing : Spaced p q C b (M^44) rs)
    (high : ∀ x ∈ xs, 112 * ((trials us rs).flatMap sample).length ≤
      1000 * M^2 * count ((trials us rs).flatMap sample) (fun ts => High z d ts x))
    (pairs : ∀ x ∈ xs, ∀ h ∈ hs, 1000 * M^2 * M^2 *
      count ((trials us rs).flatMap sample) (fun ts => Pair z d ts x h)
      ≤ 20 * ((trials us rs).flatMap sample).length) :
    ∃ E : List Int, E ⊆ xs ∧ E.Nodup ∧ xs.length ≤ 16 * M^2 * E.length ∧
      ∀ x y a t, x ∈ E → y ∈ E → Shifts p q C b L d a → Shifts p q C b L d t →
        x+a ≠ y+t → M^2 < (y+t-(x+a)).natAbs := by
  have data := trialData bound spacing big
  apply conditionalGap (U := M^44) pp qq (Nat.pow_pos hm) _ xs hs (trialNonempty us present rs)
    distinct len cover bp (fun ts ht => (data ts ht).2.1) _ _ high pairs
  · intro ts ht
    rw [(data ts ht).1]
    exact marginBudget hm hn hc hl
  · intro ts ht
    obtain ⟨vs,hv,ht⟩ := List.mem_flatMap.mp ht
    exact (spacingSample (data vs hv).2.2.1 ht).1
end Offset
