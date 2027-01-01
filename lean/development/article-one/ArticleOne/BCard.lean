import ArticleOne.BClearedBand
noncomputable section
namespace I6B
open ArticleI
open scoped Classical
variable {S : Alphabet} {N c : ℕ}

def inner (S : Alphabet) (N : ℕ) := (Finset.range N).filter (generated S)

theorem val_dil (hs : Bases S) (v : S → ℕ) : (ν (dil v) : S → ℕ) = v := by
  funext g
  simpa [ν] using dil_shift hs v (show 0 < 1 by decide) g

theorem recover_dil (hs : Bases S) {m : ℕ} (p : generated S m) :
    dil (ν m : S → ℕ) = m := by
  obtain ⟨v,rfl⟩ := p
  rw [val_dil hs]

theorem inner_lower (hs : Bases S) (g : S) (B : ℕ) :
    B ^ S.card ≤ (inner S (prodBase S ^ B)).card := by
  let f : (S → Fin B) → ↥(inner S (prodBase S ^ B)) := fun v =>
    ⟨dil (fun i => (v i).val),Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by
      rw [prodBase,← Finset.prod_pow]
      apply Finset.prod_lt_prod₀ (fun i _ => pow_pos (Nat.zero_lt_of_lt (hs.gt i)) _)
      · intro i _; exact Nat.pow_le_pow_right (Nat.zero_lt_of_lt (hs.gt i)) (v i).isLt.le
      exact ⟨g,Finset.mem_univ _,Nat.pow_lt_pow_right (hs.gt g) (v g).isLt⟩),_,rfl⟩⟩
  have inj : Function.Injective f := by
    intro v w eq
    have H := congrArg (fun x => (ν x.val : S → ℕ)) eq
    simp only [f,val_dil hs] at H
    exact funext fun i => Fin.ext (congrFun H i)
  simpa [Fintype.card_fun] using Fintype.card_le_of_injective f inj

theorem band_close (hs : Bases S) (g : S) {m n : ℕ} (pm : generated S m)
    (pn : generated S n) (lo : N ≤ m) (hi : n < c*N)
    (eq : ∀ i : S, i ≠ g → ν m i = ν n i) :
    ν n g < ν m g + (Nat.log 2 c + 1) := by
  by_contra! h
  let d := ν n g - ν m g
  have E : n = m*g.val^d := by
    have W : (ν n : S → ℕ) = fun i => ν m i + if i = g then d else 0 := by
      funext i
      by_cases z : i = g
      · subst i; simp [d]; omega
      simp [z,eq i z]
    conv => lhs; rw [← recover_dil hs pn,W]
    simp only [dil,pow_add,Finset.prod_mul_distrib]
    rw [Finset.prod_eq_single g (f := fun i : S => i.val ^ (if i = g then d else 0))]
    · simp only [ite_true]; exact congrArg (· * g.val^d) (recover_dil hs pm)
    · intro i _ z; simp [z]
    simp
  have gt : c < g.val^d := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) c).trans_le
    ((Nat.pow_le_pow_right (by decide : 0 < 2) (show Nat.log 2 c + 1 ≤ d by unfold d; omega)).trans
      (Nat.pow_le_pow_left (hs.gt g) _))
  rw [E,mul_comm] at hi
  exact hi.not_ge (Nat.mul_le_mul gt.le lo)

theorem band_upper (hs : Bases S) (g : S) (N c : ℕ) :
    (band S N c).card ≤ (Nat.log 2 c + 1)*(Nat.log 2 (c*N)+1)^(S.card-1) := by
  let L := Nat.log 2 c + 1
  let B := Nat.log 2 (c*N) + 1
  let T := (Finset.univ : Finset S).erase g
  have E (m : ↥(band S N c)) := Finset.mem_filter.mp m.property
  have small (m : ↥(band S N c)) (i : S) : ν m.val i < B := by
    apply Nat.lt_succ_of_le
    exact (padicValNat_le_nat_log _).trans ((Nat.log_mono_right
      (Finset.mem_range.mp (E m).1).le).trans (cap_log hs _ i))
  let f : ↥(band S N c) → Fin L × (↥T → Fin B) := fun m =>
    (⟨ν m.val g % L,Nat.mod_lt _ (Nat.succ_pos _)⟩,fun i => ⟨_,small m i.val⟩)
  have inj : Function.Injective f := by
    intro m n e
    have same : ∀ i : S, i ≠ g → ν m.val i = ν n.val i := by
      intro i ne
      exact congrArg Fin.val (congrFun (congrArg Prod.snd e)
        ⟨i,Finset.mem_erase.mpr ⟨ne,Finset.mem_univ _⟩⟩)
    have h1 := band_close hs g (E m).2.1 (E n).2.1 (E m).2.2 (Finset.mem_range.mp (E n).1) same
    have h2 := band_close hs g (E n).2.1 (E m).2.1 (E n).2.2 (Finset.mem_range.mp (E m).1)
      (fun i hi => (same i hi).symm)
    have r : ν m.val g ≡ ν n.val g [MOD L] := congrArg Fin.val (congrArg Prod.fst e)
    have W : (ν m.val : S → ℕ) = ν n.val := by
      funext i
      by_cases z : i = g
      · subst i
        exact r.eq_of_abs_lt (by unfold L; rw [abs_lt]; omega)
      exact same i z
    exact Subtype.ext ((recover_dil hs (E m).2.1).symm.trans
      ((congrArg dil W).trans (recover_dil hs (E n).2.1)))
  simpa [L,B,T,Fintype.card_fun,Finset.card_erase_of_mem] using Fintype.card_le_of_injective f inj
end I6B
