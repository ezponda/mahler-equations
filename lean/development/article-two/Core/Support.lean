import Core.Rows
noncomputable section
namespace II107
open II105 II106
open scoped Classical
variable {K : Type} [Field K] [CharZero K] {l q : ℕ} [Fact l.Prime]
    {I : Type} {G : I → Type} (t : Data l q I G)
variable {N : I → Set (K × K)}
theorem sumAt {J T : Type} (s : Finset J) (a : J → AffineRow K T) (z : T)
    (h : ∀ i ∈ s, (a i).2 z = 0) : (∑ i ∈ s, a i).2 z = 0 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    simp [h i (by simp),ih (fun j hj => h j (by simp [hj]))]
theorem shiftedOff (b : Block N) (g : G b.1) (n i r s : ℕ) (u : Index q G N)
    (hu : u.val.1 ≠ b) : (shifted N b g (q := q) n i r s).2 u = 0 := by
  unfold shifted
  split
  · rw [coordinate,Finsupp.single_apply,if_neg]
    exact fun e => hu (congrArg (fun v : Index q G N => v.val.1) e.symm)
  · rfl
theorem rowOff (α : K) (h : ℕ) (z u : Index q G N) (hu : u.val.1 ≠ z.val.1) :
    (row t N α h z).2 u = 0 := by
  rcases z with ⟨⟨b,g,n,j,r,s⟩,hn,hc⟩
  change u.val.1 ≠ b at hu
  simp only [row,Prod.snd_add,Finsupp.add_apply,Finsupp.zero_apply,zero_add]
  apply sumAt
  intro d _
  apply sumAt
  intro i _
  split_ifs <;> simp [Finsupp.smul_apply,shiftedOff b g _ _ _ _ u hu]
theorem advanceOff (α : K) (h k : ℕ) (z u : Index q G N) (hu : u.val.1 ≠ z.val.1) :
    (advance (row t N α) h z k).2 u = 0 := by
  induction k generalizing u with
  | zero =>
    simp only [advance,coordinate,Finsupp.single_apply]
    exact if_neg (fun e => hu (congrArg (fun v : Index q G N => v.val.1) e.symm))
  | succ k ih =>
    simp only [advance,substitute,Finsupp.sum,Prod.snd_add,Finsupp.add_apply,Finsupp.zero_apply,zero_add]
    apply sumAt
    intro w hw
    by_cases h' : u.val.1 = w.val.1
    · have hne : w.val.1 ≠ z.val.1 := fun e => hu (h'.trans e)
      have hz := ih w hne
      exact False.elim (Finsupp.mem_support_iff.mp hw hz)
    · simp [Finsupp.smul_apply,rowOff t _ _ _ _ h']
