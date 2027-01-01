import ArticleOne.BNumerator
import ArticleOne.BBandFin
noncomputable section
namespace I6B
open ArticleI
open scoped Classical
variable {S : Alphabet} {M b D l N C : ℕ} {e : S → ℕ} {I : Type} [Fintype I]

def commonHeight (M b D C R L k : ℕ) :=
  let T := Nat.log 2 R + Nat.log 2 M + b*(D+1)
  let H := height k (C*T^D)
  H + (k+1)*(H*(C*(Nat.log 2 L + 1)^D))

theorem smallInt.mono {x : K} {U V : ℕ} (h : smallInt U x) (le : U ≤ V) : smallInt V x := by
  obtain ⟨z,e,b⟩ := h
  exact ⟨z,e,b.trans le⟩

theorem band_data (a : I → Weight S M b D) (hs : Bases S) (hm : 0 < M) (hb : 0 < b)
    (norm : Normal S M e) (ind : Independent (fun i => (a i).seq))
    (int : ∀ i, Integral (a i)) (mass : ∀ i, (a i).massBound ≤ C)
    (hl : 0 < l) (t : List S)
    (p : ∀ i, Periodic (chain D l (a i).seq t)) (N : ℕ) :
    let R := factor D l t*N
    let L := modulus S M R
    ∃ (k : ℕ) (v : Fin k → Weight S L b D) (d : ℕ),
      k ≤ Fintype.card I * (band S N (factor D l t)).card ∧
      Independent (fun j => (v j).seq) ∧
      (∀ j, ∃ i, ∃ r ∈ band S N (factor D l t), (v j).seq = liftSeq r (a i).seq) ∧
      0 < d ∧ d ≤ commonHeight M b D C R L k ∧
      ∀ m : ↥(inner S N), ∃ (A : I → Fin k → K) (f : I → Polynomial K),
      LinearIndependent K A ∧
      (∀ i j, smallInt (commonHeight M b D C R L k) ((d : K)*A i j)) ∧
      (∀ i n, smallInt (commonHeight M b D C R L k) ((d : K)*(f i).coeff n)) ∧
      (∀ i, (f i).natDegree ≤ L) ∧
      ∀ i, Represents (PowerSeries.mk (fun n => liftSeq m.val (a i).seq n -
        ∑ j, A i j * (v j).seq n)) (f i) (den L) := by
  intro R L
  obtain ⟨k,v,card,li,src,rows⟩ := band_fin a hs norm ind hl t p N
  have sources (j : Fin k) : ∃ i, ∃ r, generated S r ∧ (v j).seq = liftSeq r (a i).seq := by
    obtain ⟨i,r,hr,eq⟩ := src j
    exact ⟨i,r,(Finset.mem_filter.mp hr).2.1,eq⟩
  have T := thresholds hs norm hm R b D
  obtain ⟨d,pos,hd,bd⟩ := band_denominator a hs norm hm hb int mass
    (Nat.add_pos_right _ (Nat.mul_pos hb (Nat.succ_pos D))) T v li sources
  rw [Fintype.card_fin] at hd bd
  refine ⟨k,v,d,card,li,src,pos,hd.trans (Nat.le_add_right _ _),?_⟩
  intro m
  obtain ⟨mn,pm⟩ := Finset.mem_filter.mp m.property
  have sm := Finset.mem_range.mp mn
  obtain ⟨A,hA,h⟩ := rows m.val pm sm
  have posL : 0 < L := Nat.mul_pos (dil_pos hs _) hm
  have posF : 0 < factor D l t := by
    apply List.prod_pos
    intro x hx
    obtain ⟨g,_,rfl⟩ := List.mem_map.mp hx
    exact pow_pos (Nat.zero_lt_of_lt (hs.gt g)) _
  have small : m.val ≤ R := sm.le.trans (Nat.le_mul_of_pos_left N posF)
  have E := fun i => bd m.val pm small i (A i) (h i)
  choose f rep deg co using fun i => band_numerator a hs int mass v sources i pm (A i) hd (E i) posL (h i)
  simp only [Fintype.card_fin] at co
  exact ⟨A,f,hA,fun i j => (E i j).mono (Nat.le_add_right _ _),
    fun i n => (co i n).mono (Nat.le_add_left _ _),deg,rep⟩
end I6B
