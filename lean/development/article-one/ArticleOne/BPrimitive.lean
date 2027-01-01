import ArticleOne.BKernel
noncomputable section
namespace I6B
open ArticleI
open scoped Classical
variable {S : Alphabet} {M b D : ℕ}

def primitive (S : Alphabet) (n : ℕ) := ∀ g : S, ¬g.val ∣ n

theorem primitive_iff (hs : Bases S) {n : ℕ} (hn : 0 < n) :
    primitive S n ↔ (ν n : S → ℕ) = 0 := by
  constructor
  · intro h
    funext g
    have H := h g
    have E := @padicValNat_dvd_iff_le_of_ne_one g.val (hs.gt g).ne' n 1 hn.ne'
    simp only [pow_one] at E
    change padicValNat g.val n = 0
    omega
  intro h g d
  have E := (padicValNat_dvd_iff_le_of_ne_one (hs.gt g).ne' hn.ne' (n := 1)).mp
    (by simpa using d)
  have Z : padicValNat g.val n = 0 := congrFun h g
  omega

theorem decompose_index (hs : Bases S) {n : ℕ} (hn : 0 < n) :
    ∃ r : ℕ, 0 < r ∧ primitive S r ∧ n = dil (ν n : S → ℕ)*r := by
  have dvd : dil (ν n : S → ℕ) ∣ n := by
    unfold dil
    generalize (Finset.univ : Finset S) = t
    induction t using Finset.induction_on with
    | empty => simp
    | @insert g t out ih =>
      rw [Finset.prod_insert out]
      have co : (g.val^ν n g).Coprime (∏ i ∈ t, i.val^ν n i) := by
        apply Nat.Coprime.prod_right
        intro i hi
        exact ((hs.cop (show g ≠ i by rintro rfl; contradiction)).pow_left _).pow_right _
      exact co.mul_dvd_of_dvd_of_dvd pow_padicValNat_dvd ih
  obtain ⟨r,h⟩ := dvd
  have p := Nat.pos_of_mul_pos_left (h ▸ hn : 0 < dil (ν n : S → ℕ)*r)
  refine ⟨r,p,(primitive_iff hs p).mpr ?_,h⟩
  funext g
  have H := dil_shift hs (ν n) p g
  rw [← h] at H
  change ν r g = 0; omega

def primitiveWeight (a : Weight S M b D) (v : S → ℕ) (r : ℕ) :=
  if primitive S r then a.read (dil v*r) v else 0

theorem primitive_period (a : Weight S M b D) (v : S → ℕ) :
    HasPeriod (M * prodBase S) (primitiveWeight a v) := by
  intro n m _ _ e
  have E : primitive S n ↔ primitive S m := forall_congr' fun g =>
    not_congr (e.dvd_iff (dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ (Finset.mem_univ g)) _))
  simp only [primitiveWeight,E]
  rw [a.residue ((e.of_dvd (dvd_mul_right _ _)).mul_left (dil v))]

theorem primitive_read (a : Weight S M b D) (hs : Bases S) (v : S → ℕ)
    {r : ℕ} (hr : 0 < r) (p : primitive S r) :
    primitiveWeight a v r = a.seq (dil v*r) := by
  have E : (ν (dil v*r) : S → ℕ) = v := by
    funext i
    rw [dil_shift hs _ hr,(primitive_iff hs hr).mp p]
    simp
  rw [primitiveWeight,ite_eq_left p,a.at_pos (Nat.mul_pos (dil_pos hs _) hr),E]
end I6B
