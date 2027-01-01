import ArticleOne.BNormal
import Mathlib.FieldTheory.Finite.Basic
noncomputable section
namespace I6B
open ArticleI
open scoped Classical
variable {S : Alphabet} {M b : ℕ} {e : S → ℕ}

theorem common_step (hm : 0 < M) (hb : 0 < b) (norm : Normal S M e) :
    ∃ l : ℕ, 0 < l ∧ b ∣ l ∧ ∀ g : S, ∃ N,
      M = g.val ^ e g * N ∧ g.val.Coprime N ∧ g.val ^ l ≡ 1 [MOD N] := by
  choose N eq cop using norm
  let L := ∏ g : S, Nat.totient (N g)
  have pos : 0 < L := Finset.prod_pos fun g _ => Nat.totient_pos.mpr
    (Nat.pos_of_mul_pos_left (eq g ▸ hm : 0 < g.val ^ e g * N g))
  refine ⟨b * L,Nat.mul_pos hb pos,dvd_mul_right _ _,fun g => ⟨N g,eq g,cop g,?_⟩⟩
  have dv : Nat.totient (N g) ∣ b * L := dvd_mul_of_dvd_right
    (Finset.dvd_prod_of_mem _ (Finset.mem_univ g)) _
  obtain ⟨k,hk⟩ := dv
  rw [hk,pow_mul]
  simpa only [one_pow] using (Nat.ModEq.pow_totient (cop g)).pow k
end I6B
