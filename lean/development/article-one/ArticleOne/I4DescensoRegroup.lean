import ArticleOne.I4DescensoLow
namespace I4Descenso
open PowerSeries Finset
noncomputable section
variable {N x w : ℕ}

def Copies (x w : ℕ) (z a : PS) := Window x w (fun n => coeff n z) (fun n => coeff n a)

theorem Copies.sum {I : Type} (s : Finset I) (f g : I → PS)
    (h : ∀ i ∈ s, Copies x w (f i) (g i)) :
    Copies x w (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  constructor
  · intro n hn lt
    rw [map_sum]
    exact sum_eq_zero fun i hi => (h i hi).gap n hn lt
  · intro n hn
    rw [map_sum,map_sum]
    exact sum_congr rfl fun i hi => (h i hi).copy n hn

theorem Copies.smul {f g : PS} (h : Copies x w f g) (c : ℚ) :
    Copies x w (c • f) (c • g) := by
  constructor
  · intro n hn lt
    rw [map_smul,h.gap n hn lt,smul_zero]
  · intro n hn
    rw [map_smul,map_smul,h.copy n hn]

theorem Copies.low {f g f' g' : PS} (h : Copies x w f g)
    (hf : Low (x+w) f f') (hg : Low w g g') : Copies x w f' g' := by
  constructor
  · intro n hn lt
    rw [← hf n (by omega),h.gap n hn lt]
  · intro n hn
    rw [← hf (x+n) (by omega),← hg n hn,h.copy n hn]

/-- Nonzero coefficients select one dilation per labelled copy.
No nonvanishing hypothesis on individual partial sums is needed. -/
theorem pick {I : Type} (s : Slots N) (A : Fin N → Finset I) (f : Fin N → I → PS)
    (z : PS) (n : ℕ) (nz : coeff n (z * ∏ k ∈ s, ∑ a ∈ A k, f k a) ≠ 0) :
    ∃ b : Fin N → Option I, (∀ k ∈ s, ∃ a ∈ A k, b k = some a) ∧
      coeff n (z * ∏ k ∈ s, (b k).elim (0:PS) (f k)) ≠ 0 := by
  classical
  induction s using Finset.induction_on generalizing z with
  | empty => exact ⟨fun _ => none,by simp,by simpa using nz⟩
  | @insert k s hk ih =>
    rw [prod_insert hk,← mul_assoc,mul_sum,Finset.sum_mul,map_sum] at nz
    obtain ⟨a,ha,ne⟩ := exists_ne_zero_of_sum_ne_zero nz
    obtain ⟨b,hb,h⟩ := ih (z*f k a) ne
    refine ⟨Function.update b k (some a),?_,?_⟩
    · intro l hl
      rcases mem_insert.mp hl with rfl|hs
      · exact ⟨a,ha,by simp⟩
      · simpa [Function.update_of_ne (ne_of_mem_of_not_mem hs hk)] using hb l hs
    · rw [prod_insert hk,← mul_assoc,Function.update_self]
      have eq : (∏ l ∈ s, (Function.update b k (some a) l).elim (0:PS) (f l)) =
          ∏ l ∈ s, (b l).elim (0:PS) (f l) :=
        prod_congr rfl fun l hl => by rw [Function.update_of_ne (ne_of_mem_of_not_mem hl hk)]
      rw [eq]
      exact h

def translate (s : Slots N) (x : ℕ) (J : PS) (plus Y : Fin N → PS) : PS :=
  ∑ t ∈ s.powerset, coeff x (J * ∏ k ∈ t, plus k) • ∏ k ∈ s \ t, Y k

theorem regroup (s : Slots N) (jp jm : PS) (plus minus : Fin N → PS)
    (high : ∀ k ∈ s, ∀ n, coeff n (plus k) ≠ 0 → w < n)
    (shift : ∀ n, coeff n jm ≠ 0 → n ≠ 0 → w < n)
    (step : ∀ t ⊆ s, Copies x w ((jp * ∏ k ∈ t, plus k)*(jm * ∏ k ∈ s \ t, minus k))
      (coeff x (jp * ∏ k ∈ t, plus k) • (jm * ∏ k ∈ s \ t, minus k))) :
    Copies x w ((jp*jm)*∏ k ∈ s, (plus k+minus k))
      (C (coeff 0 jm) * translate s x jp plus (fun k => plus k + minus k)) := by
  rw [prod_add,mul_sum,translate,mul_sum]
  apply Copies.sum
  intro t ht
  have h := step t (mem_powerset.mp ht)
  rw [mul_mul_mul_comm jp jm]
  refine h.low (fun _ _ => rfl) ?_
  have e := (Low.constant jm shift).mul (Low.prod (s \ t) minus (fun k => plus k + minus k)
    (fun k hk => by rw [add_comm]; exact Low.addHigh _ _ (high k (mem_sdiff.mp hk).1)))
  intro n hn
  rw [mul_smul_comm,map_smul,map_smul,e n hn]
end
end I4Descenso
