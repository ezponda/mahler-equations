import ArticleOne.BDilate
import ArticleOne.BBandBasis
import ArticleOne.BIntegral
noncomputable section
namespace I6B
open ArticleI
open scoped Classical
variable {S : Alphabet} {M b D R : ℕ} {e : S → ℕ}

def cap (R : ℕ) (g : S) := Nat.log g.val R

theorem normal_dil (hs : Bases S) (norm : Normal S M e) (w : S → ℕ) :
    Normal S (dil w*M) (fun i => w i + e i) := by
  intro g
  obtain ⟨N,eq,co⟩ := norm g
  refine ⟨(∏ i ∈ Finset.univ.erase g, i.val ^ w i)*N,?_,?_⟩
  · rw [eq,dil,← Finset.mul_prod_erase _ _ (Finset.mem_univ g),pow_add]
    ac_rfl
  apply Nat.Coprime.mul_right _ co
  apply Nat.Coprime.prod_right
  intro i hi
  exact (hs.cop (Finset.mem_erase.mp hi).1.symm).pow_right _

theorem cap_dvd (hs : Bases S) (w : S → ℕ) (h : dil w ≤ R) :
    dil w ∣ dil (cap R : S → ℕ) := by
  apply Finset.prod_dvd_prod_of_dvd
  intro i _
  apply pow_dvd_pow
  apply Nat.le_log_of_pow_le (hs.gt i)
  exact (Nat.le_of_dvd (dil_pos hs w) (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))).trans h

theorem cap_bound (S : Alphabet) (hr : 0 < R) :
    dil (cap R : S → ℕ) ≤ R ^ S.card := by
  calc
    _ ≤ ∏ _i : S, R := Finset.prod_le_prod (fun i _ => Nat.pow_log_le_self _ hr.ne')
    _ = _ := by simp

theorem lift_weight (a : Weight S M b D) (hs : Bases S)
    {j : ℕ} (p : generated S j) (h : j ≤ R) :
    ∃ v : Weight S (dil (cap R : S → ℕ)*M) b D, v.seq = liftSeq j a.seq := by
  obtain ⟨w,rfl⟩ := p
  have hp := Nat.mul_pos (dil_pos hs (cap R)) a.indexPos
  refine ⟨(a.dilate hs w).refineMod hp,?_⟩
  rw [Weight.refine_seq _ hp (mul_dvd_mul (cap_dvd hs w h) dvd_rfl),Weight.dilate_seq]

variable {I J : Type} [Fintype I] [Fintype J]

theorem exact_remainder (hs : Bases S) (norm : Normal S M e) (a : Weight S M b D)
    (v : J → Weight S M b D) (A : J → K)
    (eq : ∑ j, A j • periods.mkQ (v j).seq = periods.mkQ a.seq) :
    HasPeriod M (fun n => a.seq n - ∑ j, A j * (v j).seq n) := by
  let u := combine v a.indexPos a.maskPos A
  have E : u.seq = ∑ j, A j • (v j).seq := by funext n; simp [u,combine_seq]
  have z : Periodic (minus a u).seq := by
    change _ ∈ periods
    apply (Submodule.Quotient.mk_eq_zero periods).mp
    change periods.mkQ _ = 0
    rw [minus_seq,E,map_sub,map_sum]
    simp only [map_smul,eq,sub_self]
  have H := (test13A (minus a u) hs norm).2.2.mp z
  rw [minus_seq,E] at H
  convert H using 1
  funext n; simp

def modulus (S : Alphabet) (M R : ℕ) := dil (cap R : S → ℕ)*M

theorem band_presentation (a : I → Weight S M b D) (hs : Bases S)
    (norm : Normal S M e) (ind : Independent (fun i => (a i).seq))
    (hl : 0 < l) (t : List S)
    (p : ∀ i, Periodic (chain D l (a i).seq t)) (N : ℕ) :
    ∃ (J : Type) (_ : Fintype J) (v : J → Weight S (modulus S M (factor D l t*N)) b D),
      Fintype.card J ≤ Fintype.card I * (band S N (factor D l t)).card ∧
      Independent (fun j => (v j).seq) ∧
      (∀ j, ∃ i, ∃ r ∈ band S N (factor D l t), (v j).seq = liftSeq r (a i).seq) ∧
      ∀ m, generated S m → m < N → ∃ A : I → J → K, LinearIndependent K A ∧
        ∀ i, HasPeriod (modulus S M (factor D l t*N))
          (fun n => liftSeq m (a i).seq n - ∑ j, A i j * (v j).seq n) := by
  obtain ⟨J,fin,f,inj,li,H⟩ := band_basis hs hl t (fun i => (a i).seq) ind p N
  let R := factor D l t*N
  have E (j : J) := Finset.mem_filter.mp (f j).2.property
  choose v hv using fun j => lift_weight (a (f j).1) hs (E j).2.1
    (Finset.mem_range.mp (E j).1).le
  refine ⟨J,fin,v,?_,(quotient_indep v).mp ?_,fun j => ⟨(f j).1,_,(f j).2.property,hv j⟩,?_⟩
  · simpa using Fintype.card_le_of_injective f inj
  · simp_rw [hv]; exact li
  intro m pm small
  obtain ⟨A,la,eq⟩ := H m pm small
  refine ⟨A,la,fun i => ?_⟩
  have pos : 0 < factor D l t := by
    apply List.prod_pos
    intro x hx
    obtain ⟨g,_,rfl⟩ := List.mem_map.mp hx
    exact pow_pos (Nat.zero_lt_of_lt (hs.gt g)) _
  obtain ⟨w,hw⟩ := lift_weight (a i) hs pm (small.le.trans (Nat.le_mul_of_pos_left N pos))
  rw [← hw]
  apply exact_remainder hs (normal_dil hs norm (cap R)) w v (A i)
  simp_rw [hw,hv]
  exact eq i
end I6B
