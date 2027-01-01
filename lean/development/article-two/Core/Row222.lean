import Core.Return195
import Core.Rows
noncomputable section
namespace II222
open II105 II106 II107 II195 Finset
abbrev Lab (q : ℕ) := {n : ℕ // 0 < n ∧ n.Coprime q}
variable {K : Type} [Field K] [CharZero K] {q : ℕ}
def dest (n d : Lab q) : Lab q :=
  ⟨n.val*d.val,Nat.mul_pos n.property.1 d.property.1,n.property.2.mul_left d.property.2⟩
def coeff (A : Polynomial K) (z : K) (r j i : ℕ) :=
  (j.choose i:K) * (r:K)^i * (euler^[j-i] A).eval z
def row (S : Finset (Lab q)) (A : Lab q → Polynomial K) (g : K → ℕ → K)
    (z : K) (n : Lab q) (j : ℕ) : AffineRow K (Obs q) :=
  (g z j,0) + ∑ d ∈ S, ∑ i ∈ range (j+1),
     coeff (A d) z (q*d.val) j i • coordinate (dest n d,i)
variable (S : Finset (Lab q)) (A : Lab q → Polynomial K) (g : K → ℕ → K)
    (z : K) (n : Lab q) (j : ℕ)
theorem entry (m : Lab q) (r : ℕ) :
    (row S A g z n j).2 (m,r) = ∑ d ∈ S, ∑ i ∈ range (j+1),
      if (dest n d,i) = (m,r) then coeff (A d) z (q*d.val) j i else 0 := by
  classical
  simp [row,coordinate,Prod.snd_sum,Finsupp.finsetSum_apply,Finsupp.single_apply,mul_ite]
theorem support (m : Lab q) (r : ℕ) (h : (row S A g z n j).2 (m,r) ≠ 0) :
    ∃ d ∈ S, dest n d = m ∧ r ≤ j ∧ coeff (A d) z (q*d.val) j r ≠ 0 := by
  rw [entry] at h
  obtain ⟨d,hd,b⟩ := exists_ne_zero_of_sum_ne_zero h
  obtain ⟨i,hi,c⟩ := exists_ne_zero_of_sum_ne_zero b
  split at c
  · next e =>
      obtain ⟨eq,rfl⟩ := Prod.mk.inj e
      exact ⟨d,hd,eq,by simpa using hi,c⟩
  contradiction
theorem hit (d : Lab q) (hd : d ∈ S) (r : ℕ) (le : r ≤ j) :
    (row S A g z n j).2 (dest n d,r) = coeff (A d) z (q*d.val) j r := by
  rw [entry,Finset.sum_eq_single_of_mem d hd]
  · rw [Finset.sum_eq_single_of_mem r (by simpa using le),if_pos rfl]
    intro i _ ne
    simp [ne]
  intro b _ ne
  have neq : dest n b ≠ dest n d := fun e => ne (Subtype.ext
    (Nat.eq_of_mul_eq_mul_left n.property.1 (congrArg Subtype.val e)))
  simp [neq]
theorem diagonal (hq : 0 < q) (d : Lab q) (hd : d ∈ S) (nz : (A d).eval z ≠ 0) :
    (row S A g z n j).2 (dest n d,j) ≠ 0 := by
  rw [hit S A g z n j d hd j le_rfl]
  simp [coeff,nz,hq.ne',d.property.1.ne']
variable [Algebra K ℂ]
def disk (x : K) := 0 < ‖algebraMap K ℂ x‖ ∧ ‖algebraMap K ℂ x‖ < 1
theorem power {x : K} (h : disk x) (r : ℕ) (p : 0 < r) : disk (x^r) := by
  rw [disk,map_pow,norm_pow]
  exact ⟨pow_pos h.1 _,pow_lt_one₀ h.1.le h.2 p.ne'⟩
def jets (f : PowerSeries K) (z : K) (j : ℕ) := ev (algebraMap K ℂ z) (theta^[j] f)
def series (hq : 0 < q) (S : Finset (Lab q)) (A : Lab q → Polynomial K)
    (f : PowerSeries K) (d : Lab q) :=
    (A d).toPowerSeries * PowerSeries.expand (q*d.val) (Nat.mul_pos hq d.property.1).ne' f
theorem recurrence (hq : 0 < q) (f b : PowerSeries K)
    (eq : f = b + ∑ d ∈ S, series hq S A f d)
    (cv : ∀ z, disk z → ∀ j, conv (algebraMap K ℂ z) (theta^[j] f))
    (input : ∀ z, disk z → ∀ j, atVal (algebraMap K ℂ z) (theta^[j] b) (algebraMap K ℂ (g z j)))
    (x : K) (hx : disk x) (h : ℕ) :
    jets f (x^(q^h*n.val)) j = rowValue (row S A g (x^(q^h*n.val)) n j)
      (fun z => jets f (x^(q^(h+1)*z.1.val)) z.2) := by
  let y := x^(q^h*n.val)
  have hy : disk y := power hx _ (Nat.mul_pos (pow_pos hq _) n.property.1)
  unfold jets
  conv_lhs => rw [eq]
  rw [thetaAdd,thetaSum,row,sum_add_row,sum_rows]
  apply (show ∀ {w : ℂ} {F : PowerSeries K} {v}, atVal w F v → ev w F = v from fun h => h.2)
  apply atVal.add
  · simpa [rowValue,y] using input y hy j
  apply atVal.sum
  intro d hd
  rw [sum_rows]
  simp only [scalar_row,coordinateValue]
  apply valProduct
  intro i
  have E : (algebraMap K ℂ y)^(q*d.val) = algebraMap K ℂ (x^(q^(h+1)*(dest n d).val)) := by
    unfold y dest
    simp only [map_pow,← pow_mul,pow_succ]
    ring_nf
  rw [E]
  exact ⟨cv _ (power hx _ (Nat.mul_pos (pow_pos hq _) (dest n d).property.1)) _,rfl⟩
end II222
