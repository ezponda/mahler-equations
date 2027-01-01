import Core.Support
import Core.EventualPivot
noncomputable section
namespace II107
open II105 II106 Filter
open scoped Classical
variable {K : Type} [Field K] [CharZero K] [Algebra K ℂ] {l q : ℕ} [Fact l.Prime]
    {I : Type} {G : I → Type} (t : Data l q I G)
theorem someVertex (i : I) (x : K × K) (hq : 2 ≤ q) (hb : t.B i ≠ 0) (hx : x.1 ≠ 0) :
    ∃ d, vertex t i x d := by
  let S := (alphabet t i).filter (fun d => weight t i x d ≠ 0)
  have he : l ∈ S := by
    have ne := (Fact.out : l.Prime).ne_one
    have hp : liftP K (t.B i) ≠ 0 := by
      intro h
      exact hb (Polynomial.map_injective (algebraMap ℚ K) (algebraMap ℚ K).injective (by rw [Polynomial.map_zero]; exact h))
    simp [S,alphabet,weight,ne,hp,hx]
  have hs : S.Nonempty := ⟨l,he⟩
  obtain ⟨hd,hne⟩ := Finset.mem_filter.mp (S.max'_mem hs)
  refine ⟨S.max' hs,hd,hne,fun n => Real.log n,?_,?_⟩
  · intro a b ha hb
    dsimp only; rw [Nat.cast_mul,Real.log_mul (by positivity) (by positivity)]
  intro e he hw hne
  have ep : 0 < e := Nat.pos_of_ne_zero (by
    intro hz; have hh := letter t i hq e he; simp [hz] at hh)
  apply Real.log_lt_log (by positivity)
  exact_mod_cast lt_of_le_of_ne (S.le_max' e (Finset.mem_filter.mpr ⟨he,hw⟩)) hne

theorem eventual (i : I) (x : K × K) (hq : 2 ≤ q) (hb : t.B i ≠ 0) (hx : x.1 ≠ 0)
    (α : K) (ha : 0 < ‖algebraMap K ℂ α‖) (hz : ‖algebraMap K ℂ α‖ < 1) :
    ∀ᶠ H : ℕ in atTop, ∀ h : ℕ, ∃ d, vertex t i x d ∧ ∀ n : ℕ, 0 < n → Nat.Coprime n q →
      (weight t i x d).eval (α^(q^(H+h)*n)) ≠ 0 := by
  obtain ⟨d,hd⟩ := someVertex t i x hq hb hx
  have hp : (weight t i x d).map (algebraMap K ℂ) ≠ 0 := by
    intro h
    exact hd.2.1 (Polynomial.map_injective (algebraMap K ℂ) (algebraMap K ℂ).injective (by simpa using h))
  have ev := pivotEventually (B := Unit) q hq (fun _ => alphabet t i)
    (fun _ => vertex t i x) (fun _ a => (weight t i x a).map (algebraMap K ℂ))
    (fun _ => d) (fun _ => ⟨hd.1,hd,hp⟩) _ (norm_pos_iff.mp ha) hz
  filter_upwards [ev] with H hH
  intro h
  obtain ⟨e,_,he,hv⟩ := hH () h
  refine ⟨e,he,fun n hn hc h0 => hv n hn hc ?_⟩
  dsimp only; rw [← map_pow,Polynomial.eval_map,Polynomial.eval₂_at_apply,h0,map_zero]
