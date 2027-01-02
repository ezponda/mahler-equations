import Common
import Core.Join194
namespace II221
open Filter Real
theorem remark56 {q p L : ℕ} (prime : p.Prime) (hp : p ∣ q) (hl : p ≤ L) :
    ∃ b : ℝ, 0 < b ∧ b ≤ 1 ∧ 1-b < 1 ∧
    (∀ w : List ℕ, (∀ r ∈ w, q ∣ r ∧ r ≤ L) →
      p^w.length ∣ w.prod ∧ w.prod ≤ L^w.length) ∧
    ∀ w : ℕ → List ℕ, (∀ n, ∀ r ∈ w n, q ∣ r ∧ r ≤ L) →
      Tendsto (fun n => (w n).prod) atTop atTop →
      ∀ x : ℝ, Tendsto (fun n => (((w n).prod.factorization p : ℕ) : ℝ) *
        log p / log (w n).prod) atTop (nhds x) → b ≤ x := by
  have P := log_pos (show (1:ℝ) < p by exact_mod_cast prime.one_lt)
  have A := log_le_log (by exact_mod_cast prime.pos : (0:ℝ) < p)
    (show (p:ℝ) ≤ L by exact_mod_cast hl)
  have pos := div_pos P (P.trans_le A)
  refine ⟨_,pos,(div_le_one (P.trans_le A)).mpr A,sub_lt_self _ pos,
    Common.words hp,?_⟩
  intro w letters ht x hx
  apply ge_of_tendsto hx
  filter_upwards [ht.eventually (eventually_gt_atTop 1)] with n hn
  obtain ⟨d,h⟩ := Common.words hp (w n) (letters n)
  exact Common.share prime.one_lt hl hn
    ((prime.pow_dvd_iff_le_factorization (by omega : (w n).prod ≠ 0)).mp d) h
end II221
