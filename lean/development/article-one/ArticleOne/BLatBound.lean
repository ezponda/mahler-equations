import ArticleOne.BLattice
noncomputable section
namespace I6B.Lattice
open ArticleI
open scoped Classical
variable {α : K} (L : Lattice α) {H U : ℕ} {x y : K}

def bounded (H : ℕ) (x : K) :=
  ∃ z : Fin L.e → ℤ, (∀ i, (z i).natAbs ≤ H) ∧ ∑ i, (z i : K)*L.w i = x

def box (H : ℕ) : Finset K :=
  Finset.univ.image (fun z : Fin L.e → ↥(Finset.Icc (-(H : ℤ)) H) =>
    ∑ i, ((z i).val : K)*L.w i)

theorem mem_box (h : L.bounded H x) : x ∈ L.box H := by
  obtain ⟨z,b,rfl⟩ := h
  exact Finset.mem_image.mpr ⟨fun i => ⟨z i,Finset.mem_Icc.mpr (by have := b i; omega)⟩,
    Finset.mem_univ _,rfl⟩

theorem box_card : (L.box H).card ≤ (2*H+1)^L.e := by
  apply Finset.card_image_le.trans
  rw [Finset.card_univ,Fintype.card_fun,Fintype.card_coe,Fintype.card_fin,Int.card_Icc]
  apply Nat.pow_le_pow_left
  omega

theorem zero : L.bounded H 0 := ⟨fun _ => 0,by simp,by simp⟩

theorem mono (h : L.bounded H x) (le : H ≤ U) : L.bounded U x := by
  obtain ⟨z,b,e⟩ := h
  exact ⟨z,fun i => (b i).trans le,e⟩

theorem sub (h : L.bounded H x) (k : L.bounded U y) : L.bounded (H+U) (x-y) := by
  obtain ⟨z,b,rfl⟩ := h
  obtain ⟨w,c,rfl⟩ := k
  exact ⟨fun i => z i-w i,fun i => (Int.natAbs_sub_le _ _).trans (Nat.add_le_add (b i) (c i)),
    by simp [sub_mul,Finset.sum_sub_distrib]⟩

theorem sum {ι : Type} (s : Finset ι) (f : ι → K) (h : ∀ i ∈ s, L.bounded H (f i)) :
    L.bounded (s.card*H) (∑ i ∈ s, f i) := by
  choose! z b e using h
  refine ⟨fun j => ∑ i ∈ s, z i j,?_,?_⟩
  · intro j
    apply (Int.natAbs_sum_le _ _).trans
    simpa using Finset.sum_le_sum (s := s) (f := fun i => (z i j).natAbs)
      (g := fun _ => H) (fun i hi => b i hi j)
  simp only [Int.cast_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl e

theorem scale (h : L.bounded H x) (k : smallInt U y) : L.bounded (U*H) (y*x) := by
  obtain ⟨z,b,rfl⟩ := h
  obtain ⟨t,rfl,c⟩ := k
  refine ⟨fun i => t*z i,fun i => ?_,by simp [Finset.mul_sum,mul_assoc]⟩
  rw [Int.natAbs_mul]
  exact Nat.mul_le_mul c (b i)

def cost := 1 + L.b + (∑ i, (L.unit i).natAbs) +
    L.e * ∑ j, ∑ i, (L.mat j i).natAbs

theorem unit_bound : L.bounded L.cost 1 := by
  refine ⟨L.unit,fun i => ?_,L.one⟩
  have H := Finset.single_le_sum (f := fun i => (L.unit i).natAbs)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  unfold cost; omega

theorem theta (h : L.bounded H x) :
    L.bounded (L.cost*H) ((L.b : K)*α*x) := by
  obtain ⟨z,b,rfl⟩ := h
  let M := ∑ j, ∑ i, (L.mat j i).natAbs
  have E (j : Fin L.e) : L.bounded M ((L.b : K)*α*L.w j) := by
    refine ⟨L.mat j,fun i => ?_,L.mul j⟩
    exact (Finset.single_le_sum (f := fun i => (L.mat j i).natAbs)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans
      (Finset.single_le_sum (f := fun j => ∑ i, (L.mat j i).natAbs)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ j))
  rw [Finset.mul_sum]
  have Z (j : Fin L.e) (_ : j ∈ Finset.univ) :
      L.bounded (H*M) ((L.b : K)*α*((z j : K)*L.w j)) := by
    rw [mul_left_comm]
    exact L.scale (E j) ⟨_,rfl,b j⟩
  apply L.mono (L.sum _ _ Z)
  rw [Finset.card_univ,Fintype.card_fin,mul_comm H,← mul_assoc]
  exact Nat.mul_le_mul_right _ (Nat.le_add_left _ _)

theorem power (h : L.bounded H x) (t : ℕ) :
    L.bounded (L.cost^t*H) (((L.b : K)*α)^t*x) := by
  induction t with
  | zero => simpa
  | succ t ih => simpa only [pow_succ',mul_assoc] using L.theta ih

theorem clear_power (h : L.bounded H x) {j t : ℕ} (le : j ≤ t) :
    L.bounded (L.cost^t*H) ((L.b : K)^t * (x*α^j)) := by
  have b : L.b ≤ L.cost := by unfold cost; omega
  have small : smallInt (L.cost^(t-j)) ((L.b : K)^(t-j)) :=
    ⟨(L.b^(t-j) : ℕ),by simp,by simpa using Nat.pow_le_pow_left b (t-j)⟩
  have E := L.scale (L.power h j) small
  rw [← mul_assoc,← pow_add,Nat.sub_add_cancel le,mul_pow,← mul_assoc,← mul_assoc,
    ← pow_add,Nat.sub_add_cancel le] at E
  rwa [mul_comm x,← mul_assoc]
end I6B.Lattice
