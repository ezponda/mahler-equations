import WindowInverseSlot

/-! No partition of a minimal sum is counted as a separate witness.
Once the raw occurrence labels are fixed, the slot and the owner
of each active shift are forced by the local data. -/
noncomputable section
namespace ArticleI.Manuscript
open scoped Classical
open Finset Filter

variable {S : Alphabet} {I M Y : Type} [Fintype I] [Fintype M] [Fintype Y]
variable {J : ℕ} {a : I → S →₀ ℕ}

omit [Fintype I] in
theorem windowNearOwner {i j : I} {p q : S}
    (eq : windowNearEmbedding S J i p = windowNearEmbedding S J j q) : i = j := by
  exact congrArg Prod.fst (Sum.inr.inj eq)

variable {w : WindowDegrees I M (WindowBoxTag S J I) Y}

def IdentifiesWindow (a : I → S →₀ ℕ) (copy : M → WindowOccurrence S)
    (pair : w.Match) (B : ℕ) : Prop :=
  (∀ i, ∃ b : ℕ, 0 < b ∧ b ≤ B ∧ index S (a i) = b*(copy (pair.copy i)).s) ∧
  (∀ i k, k ∈ pair.used i → ∃ p : S, k = windowNearEmbedding S J i p) ∧
  ∀ k, 0 < w.shift k → ∃ i, k ∈ pair.used i

omit [Fintype M] in
/-- An isolated term gives an exact slot quotient and a unique
geometric owner for every positive shift. -/
theorem identifiesWindow (hs : PrimeSet S) (L δ m : ℝ)
    (u : I → ℕ) (copy : M → WindowOccurrence S) (regular : Finset I)
    (target : ∀ i, w.target i = u i*index S (a i))
    (mixed : ∀ j, w.mixed j = (copy j).degree)
    (e : WindowBoxTag S J I → ℕ) (shift : ∀ k, w.shift k = e k*windowBoxSize S a L δ m k)
    (isolated : w.Isolated (a := a) u copy regular) :
    ∃ pair : w.Match, IdentifiesWindow a copy pair (∏ p : S, p.val) := by
  obtain ⟨pair,reg,other,_,none,_⟩ := isolated
  refine ⟨pair,?_,?_,?_⟩
  · intro i
    by_cases hi : i ∈ regular
    · obtain ⟨_,T,tags,present,form⟩ := reg i hi
      let g (p : S) := e (windowNearEmbedding S J i p)
      have A : (∑ k ∈ pair.used i, w.shift k) =
          ∑ p ∈ T, g p*nearWindowBox S (a i) p (windowPadding S L δ) := by
        rw [← tags,sum_map]
        apply sum_congr rfl
        intro p _
        rw [shift]
        rfl
      have room : ∑ p ∈ T, g p*nearWindowBox S (a i) p (windowPadding S L δ) < u i*index S (a i) := by
        rw [← A,← target,pair.block,mixed]
        exact Nat.lt_add_of_pos_left (Nat.mul_pos (copy _).positive (copy _).dilationPositive)
      have inv := inverseWindowSlot S hs (a i) (windowPadding S L δ) g T
        (copy (pair.copy i)).label.conductor (u i) (copy _).label.conductor_pos present room
      let b := ∏ p ∈ T, p.val
      have bp : 0 < b := prod_pos (fun p _ => (hs p p.property).pos)
      have bound : b ≤ ∏ p : S, p.val := by
        apply prod_le_prod_of_subset_of_one_le₀ (subset_univ _) (fun _ _ => Nat.zero_le _)
        intro p _ _
        exact (hs p p.property).pos
      refine ⟨b,bp,bound,?_⟩
      rw [form.1,mul_comm]
      exact inv.2.2.2.1.symm
    · have hprod : 0 < ∏ p : S, p.val := prod_pos (fun (p : S) _ => (hs p p.property).pos)
      exact ⟨1,Nat.one_pos,Nat.succ_le_of_lt hprod,by rw [(other i hi).2.2,one_mul]⟩
  · intro i k hk
    by_cases hi : i ∈ regular
    · obtain ⟨_,T,tags,_,_⟩ := reg i hi
      rw [← tags] at hk
      obtain ⟨p,_,rfl⟩ := mem_map.mp hk
      exact ⟨p,rfl⟩
    · rw [(other i hi).2.1] at hk
      exact (notMem_empty _ hk).elim
  · intro k pos
    by_contra! h
    exact pos.ne' (none k h)

/-- All admissible matchings of the same term identify the same
permutation and the same labelled subsets of used shifts. -/
theorem windowAssignmentUnique (S : Alphabet) (hs : PrimeSet S) (η : ℝ) (ηp : 0 < η) :
    ∀ᶠ L : ℝ in atTop, ∀ {I M Y : Type} [Fintype I] [Fintype M] [Fintype Y]
      {J : ℕ} (a : I → S →₀ ℕ) (w : WindowDegrees I M (WindowBoxTag S J I) Y)
      (copies : M → WindowOccurrence S) (l r : w.Match),
      (∀ i j, i ≠ j →
        η ≤ ‖(fun v : S => (a i v : ℝ)/Real.log L) - (fun v : S => (a j v : ℝ)/Real.log L)‖) →
      IdentifiesWindow a copies l (∏ p : S, p.val) →
      IdentifiesWindow a copies r (∏ p : S, p.val) →
      l.copy = r.copy ∧ l.used = r.used := by
  filter_upwards [windowSlotUnique S hs η ηp (∏ p : S, p.val)] with L unique
  intro I M Y _ _ _ J a w copies l r separated Lform Rform
  have copyId (i : I) : l.copy i = r.copy i := by
    let j := r.copy.symm (l.copy i)
    have same : r.copy j = l.copy i := r.copy.apply_symm_apply _
    obtain ⟨bi,bi0,biB,hi⟩ := Lform.1 i
    obtain ⟨bj,bj0,bjB,hj⟩ := Rform.1 j
    rw [same] at hj
    have eq := unique a i j (copies (l.copy i)).s bi bj separated bi0 bj0 biB bjB hi hj
    exact same.symm.trans (congrArg r.copy eq.symm)
  refine ⟨Equiv.ext copyId,?_⟩
  have belongs (l r : w.Match) (hl : IdentifiesWindow a copies l (∏ p : S, p.val))
      (hr : IdentifiesWindow a copies r (∏ p : S, p.val))
      (i : I) (k : WindowBoxTag S J I) (hk : k ∈ l.used i) : k ∈ r.used i := by
    obtain ⟨j,hj⟩ := hr.2.2 k (l.activeShift i k hk)
    obtain ⟨p,hp⟩ := hl.2.1 i k hk
    obtain ⟨q,hq⟩ := hr.2.1 j k hj
    exact (windowNearOwner (hp.symm.trans hq)).symm ▸ hj
  exact funext fun i => Finset.ext fun k => ⟨belongs l r Lform Rform i k,belongs r l Rform Lform i k⟩

end ArticleI.Manuscript
