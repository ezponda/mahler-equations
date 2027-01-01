import ArticleOne.I4BaseLocalSieve
noncomputable section
namespace I4Base.Moduli
open ArticleI Finset
open scoped Classical

def mass (A : Alphabet) := ∏ p ∈ A, weight p
def wave (k : ℕ) (A : Alphabet) (n : ℕ) := ∏ p ∈ A, test k p n
def mask (k : ℕ) (A : Alphabet) (p : ℕ) (x : ZMod p) :=
  if p ∈ A then test k p x else 1

variable {A B U : Alphabet} {k : ℕ}
theorem masked (h : A ⊆ U) (n : ℕ) :
    (∏ p ∈ U, mask k A p n) = wave k A n := by
  unfold mask wave
  rw [← prod_filter,show U.filter (· ∈ A) = A by ext p; simp; exact fun t => h t]

theorem orthogonal (h : ∀ p ∈ A ∪ B, Legal k p) :
    (∑ n ∈ range (modulus (A ∪ B)), wave k A n * wave k B n) =
    (modulus (A ∪ B) : ℝ) * (if A = B then mass A else 0) := by
  let U := A ∪ B
  have ha : A ⊆ U := subset_union_left
  have hb : B ⊆ U := subset_union_right
  letI : ∀ p : U, NeZero p.val := fun p => ⟨(h p p.property).1.ne_zero⟩
  have e := crtSum U (fun p t => (h p t).1) (fun p x => mask k A p x * mask k B p x)
  simp_rw [prod_mul_distrib, masked ha, masked hb] at e
  rw [e]
  by_cases eq : A = B
  · rw [if_pos eq]
    have ua : U = A := by simp [U,eq]
    calc
      _ = ∏ p : U, (p.val : ℝ) * weight p.val := by
        apply prod_congr rfl
        intro p _
        have pa : p.val ∈ A := ua ▸ p.property
        simpa [mask,eq.symm,pa] using (moments (h p p.property)).2
      _ = _ := by
        rw [← prod_subtype U (fun _ => Iff.rfl) (fun p => (p:ℝ)*weight p),prod_mul_distrib]
        change _ = (modulus U : ℝ) * mass A
        simp [modulus,mass,ua]
  · rw [if_neg eq,mul_zero]
    have d : ∃ p : U, ¬ (p.val ∈ A ↔ p.val ∈ B) := by
      by_contra! c
      exact eq (Finset.ext fun p => ⟨fun t => (c ⟨p,ha t⟩).mp t,fun t => (c ⟨p,hb t⟩).mpr t⟩)
    obtain ⟨p,hp⟩ := d
    apply prod_eq_zero (mem_univ p)
    by_cases a : p.val ∈ A <;> by_cases b : p.val ∈ B <;>
      simp [mask,a,b,(moments (h p p.property)).1] at hp ⊢
end I4Base.Moduli
