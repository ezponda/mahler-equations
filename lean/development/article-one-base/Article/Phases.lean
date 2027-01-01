import Solution

/-! Sections 8.2 and 8.5. Work in integer lifts with modulus P Q.
The sign at a residue absorbs the random offset. -/
namespace Article.Phases
open Mixed

structure Row where
  P : Nat
  Q : Nat
  A : Int
  B : Int
  u : Int
  sign : Int → Bool
  bezout : A * Q = B * P + 1

def Row.rate (r : Row) := r.u * r.A * r.Q
def Row.vote (r : Row) : SignRow := fun x => r.sign (r.rate * x)

def Safe (r : Row) (x : Int) (radius : Nat) : Prop :=
  ∀ k e : Int, e.natAbs ≤ radius →
    r.sign (r.rate * x + k * (r.P : Int) * r.Q + e) = r.vote x

/-- All eligible multiples, with an explicit factorization of a supported divisor.
In the application b is the rounded lower cutoff and L the upper cutoff. -/
def Eligible (p q C b L n : Nat) : Prop :=
  n ≤ L ∧ ∃ i j c : Nat, c ≤ C ∧ b ≤ p^i * q^j * c ∧ p^i * q^j * c ∣ n

def Spaced (p q C b U : Nat) (rs : List Row) : Prop :=
  (∀ r ∈ rs, (∃ i, r.P = p^i) ∧ (∃ j, r.Q = q^j) ∧ r.u.natAbs ≤ U) ∧
  rs.Pairwise (fun r s => r.P * s.Q * C < b)

def bad (n : Nat) (r : Row) : Nat := if r.P ∣ n ∨ r.Q ∣ n then 0 else 1

theorem oneException {p q C b U L n : Nat} {rs : List Row}
    (pp : p > 0) (qq : q > 0) (hs : Spaced p q C b U rs) (hn : Eligible p q C b L n) :
    (rs.map (bad n)).sum ≤ 1 := by
  obtain ⟨_,i,j,c,hc,hb,hd⟩ := hn
  induction rs with
  | nil => simp
  | cons r rs ih =>
    obtain ⟨hall,hpair⟩ := hs
    obtain ⟨hcross,ht⟩ := List.pairwise_cons.mp hpair
    have htail := ih ⟨fun s h => hall s (by simp [h]),ht⟩
    rw [List.map_cons, List.sum_cons]
    by_cases hr : r.P ∣ n ∨ r.Q ∣ n
    · simpa [bad,hr] using htail
    obtain ⟨a,ha⟩ := (hall r (by simp)).1
    have hp : i < a := by
      apply Classical.byContradiction; intro h
      apply hr
      left
      rw [ha]
      exact Nat.dvd_trans (Nat.pow_dvd_pow p (by omega : a ≤ i))
        (Nat.dvd_trans (Nat.dvd_mul_right _ (q^j)) (Nat.dvd_trans (Nat.dvd_mul_right _ c) hd))
    have hz (s : Row) (h : s ∈ rs) : bad n s = 0 := by
      obtain ⟨v,hv⟩ := (hall s (by simp [h])).2.1
      have hq : v ≤ j := by
        apply Classical.byContradiction; intro he
        have hlt := hcross s h
        rw [ha,hv] at hlt
        have small := Nat.mul_le_mul (Nat.mul_le_mul
          (Nat.pow_le_pow_right pp (Nat.le_of_lt hp))
          (Nat.pow_le_pow_right qq (by omega : j ≤ v))) hc
        omega
      have div : s.Q ∣ n := by
        rw [hv]
        exact Nat.dvd_trans (Nat.pow_dvd_pow q hq)
          (Nat.dvd_trans (Nat.dvd_mul_left _ (p^i)) (Nat.dvd_trans (Nat.dvd_mul_right _ c) hd))
      simp [bad,div]
    have zero : (rs.map (bad n)).sum = 0 := by
      rw [List.map_congr_left hz]
      clear hz htail ht hcross hall ih
      induction rs <;> simp_all
    simp [bad,hr,zero]

theorem drift {r : Row} {n L U : Nat} (hu : r.u.natAbs ≤ U)
    (hn : n ≤ L) (h : bad n r = 0) :
    ∃ k e : Int, r.rate * n = k * (r.P : Int) * r.Q + e ∧ e.natAbs ≤ U * L := by
  have h : r.P ∣ n ∨ r.Q ∣ n := by unfold bad at h; split at h <;> simp_all
  rcases h with hp|hq
  · obtain ⟨t,ht⟩ := Int.natCast_dvd_natCast.mpr hp
    refine ⟨r.u * r.A * t, 0, ?_, by simp⟩
    rw [ht, Int.add_zero]
    unfold Row.rate
    ac_rfl
  · obtain ⟨t,ht⟩ := Int.natCast_dvd_natCast.mpr hq
    refine ⟨r.u * r.B * t, r.u * n, ?_, ?_⟩
    · unfold Row.rate
      rw [Int.mul_assoc r.u r.A, r.bezout,Int.mul_add,Int.mul_one,Int.add_mul,ht]
      congr 1
      ac_rfl
    · simpa [Int.natAbs_mul] using Nat.mul_le_mul hu hn

def misses (ns : List Nat) (r : Row) := (ns.map (fun n => bad n r)).sum

theorem sumDrift {r : Row} {ns : List Nat} {L U : Nat}
    (hu : r.u.natAbs ≤ U) (hn : ∀ n ∈ ns, n ≤ L) (h : misses ns r = 0) :
    ∃ k e : Int, r.rate * (ns.sum : Int) = k * (r.P : Int) * r.Q + e ∧
      e.natAbs ≤ ns.length * (U * L) := by
  induction ns with
  | nil => exact ⟨0,0,by simp,by simp⟩
  | cons n ns ih =>
    rw [show misses (n::ns) r = bad n r + misses ns r by simp [misses]] at h
    obtain ⟨a,e,ha,he⟩ := drift hu (hn n (by simp)) (by omega)
    obtain ⟨b,f,hb,hf⟩ := ih (fun m hm => hn m (by simp [hm])) (by omega)
    refine ⟨a+b,e+f,?_,?_⟩
    · rw [List.sum_cons,Int.natCast_add,Int.mul_add,ha,hb,Int.add_mul,Int.add_mul]
      omega
    · rw [List.length_cons,Nat.succ_mul]
      have := Int.natAbs_add_le e f
      omega

theorem totalMisses {rs : List Row} {ns : List Nat}
    (h : ∀ n ∈ ns, (rs.map (bad n)).sum ≤ 1) :
    (rs.map (misses ns)).sum ≤ ns.length := by
  induction ns with
  | nil =>
    clear h
    induction rs <;> simp_all [misses]
  | cons n ns ih =>
    have h1 := h n (by simp)
    have h2 := ih (fun m hm => h m (by simp [hm]))
    have eq (l : List Row) : (l.map (misses (n::ns))).sum =
        (l.map (bad n)).sum + (l.map (misses ns)).sum := by
      induction l with
      | nil => simp
      | cons r l hl =>
        simp only [List.map_cons,List.sum_cons,hl]
        rw [show misses (n::ns) r = bad n r + misses ns r by simp [misses]]
        omega
    rw [eq,List.length_cons]
    omega

theorem stable {rs : List Row} {x : Int} {ns : List Nat} {d U L : Nat}
    (hu : ∀ r ∈ rs, r.u.natAbs ≤ U)
    (hn : ∀ n ∈ ns, n ≤ L) (hd : ns.length ≤ d)
    (margin : ∀ r ∈ rs, Safe r x (d * (U * L))) :
    changes (rs.map Row.vote) x (x + ns.sum) ≤ (rs.map (misses ns)).sum := by
  induction rs with
  | nil => simp [changes]
  | cons r rs ih =>
    have ht := ih (fun s h => hu s (by simp [h])) (fun s h => margin s (by simp [h]))
    simp only [List.map_cons,List.sum_cons,changes]
    by_cases hz : misses ns r = 0
    · obtain ⟨k,e,hk,he⟩ := sumDrift (hu r (by simp)) hn hz
      have eq : r.vote (x + ns.sum) = r.vote x := by
        unfold Row.vote
        rw [Int.mul_add,hk,← Int.add_assoc]
        exact margin r (by simp) k e (Nat.le_trans he (Nat.mul_le_mul_right _ hd))
      rw [eq, if_pos rfl]
      omega
    · split <;> omega

def Shifts (p q C b L d : Nat) (a : Int) : Prop :=
  ∃ ns : List Nat, ns.length ≤ d ∧ (∀ n ∈ ns, Eligible p q C b L n) ∧ a = ns.sum

theorem separation {p q C b U L d G : Nat} {rs : List Row}
    {E : Int → Prop} {z : Int} (pp : p > 0) (qq : q > 0) (hs : Spaced p q C b U rs)
    (hi : ∀ x, E x → z + 2 * (d : Int) ≤ score (rs.map Row.vote) x)
    (lo : ∀ x, E x → ∀ h : Int, h.natAbs ≤ G → h ≠ 0 →
      score (rs.map Row.vote) (x+h) < z - 2 * (d : Int))
    (safe : ∀ x, E x → ∀ h : Int, h.natAbs ≤ G → ∀ r ∈ rs, Safe r (x+h) (d * (U * L))) :
    ∀ x y a t, E x → E y → Shifts p q C b L d a → Shifts p q C b L d t →
      x+a ≠ y+t → G < (y+t-(x+a)).natAbs := by
  apply Solution.scoreGap (rs.map Row.vote) E (Shifts p q C b L d) d G z hi lo
  rintro x hx h hh _ ⟨ns,hd,hn,rfl⟩
  exact Nat.le_trans (stable (fun r hr => (hs.1 r hr).2.2)
    (fun n h => (hn n h).1) hd (safe x hx h hh))
    (Nat.le_trans (totalMisses (fun n h => oneException pp qq hs (hn n h))) hd)
end Article.Phases
