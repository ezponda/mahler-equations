import ArticleOne.BNormal
noncomputable section
namespace I6B
open ArticleI
variable {S : Alphabet} {M n m : ℕ} {e : S → ℕ}

theorem exact_level {g s : ℕ} (hg : 1 < g) (h : n ≡ g^s [MOD g^(s+1)]) :
    0 < n ∧ padicValNat g n = s := by
  have hn : ¬g^(s+1) ∣ n := by
    rw [h.dvd_iff dvd_rfl,Nat.pow_dvd_pow_iff_le_right hg]
    omega
  have hp : n ≠ 0 := by intro z; simp [z] at hn
  have hd : g^s ∣ n := (h.dvd_iff (pow_dvd_pow g (Nat.le_succ s))).mpr dvd_rfl
  rw [padicValNat_dvd_iff_le_of_ne_one hg.ne' hp] at hd hn
  exact ⟨by omega,by omega⟩

theorem frozen {g k : ℕ} (hg : 1 < g) (hn : 0 < n) (hm : 0 < m)
    (h : n ≡ m [MOD g^k]) (l : padicValNat g n < k) :
    padicValNat g n = padicValNat g m := by
  have E (i : ℕ) (hi : i ≤ k) : i ≤ padicValNat g n ↔ i ≤ padicValNat g m := by
    rw [← padicValNat_dvd_iff_le_of_ne_one hg.ne' hn.ne',
      ← padicValNat_dvd_iff_le_of_ne_one hg.ne' hm.ne']
    exact h.dvd_iff (pow_dvd_pow _ hi)
  have := E _ l.le
  have := E _ l
  omega

theorem vary (hs : Bases S) (norm : Normal S M e) (hn : 0 < n)
    (g : S) (free : e g ≤ ν n g) {T : ℕ} (ht : 0 < T) :
    ∃ (f : ℕ → ℕ) (r : ℕ),
      (∀ s, e g ≤ s → 0 < f s ∧ f s ≡ n [MOD M] ∧
        (ν (f s) : S → ℕ) = Function.update (ν n) g s) ∧
      ∀ s t, r ≤ s → r ≤ t → f s ≡ f t [MOD T] := by
  classical
  obtain ⟨N,hnorm,co⟩ := norm g
  obtain ⟨U,r,_,_,cu,_,dv⟩ := strip g.val T ht
  let R := ∏ i ∈ Finset.univ.erase g, i.val ^ (ν n i + 1)
  have cr : g.val.Coprime R := Nat.Coprime.prod_right fun i hi =>
    (hs.cop (Finset.mem_erase.mp hi).1.symm).pow_right _
  have crt (s : ℕ) := Nat.chineseRemainder
    (((co.mul_right cu).mul_right cr).pow_left (s+1)) (g.val^s) n
  let f (s : ℕ) := (crt s).val
  have A (s : ℕ) : f s ≡ g.val^s [MOD g.val^(s+1)] := (crt s).property.1
  have B (s : ℕ) : f s ≡ n [MOD N*U*R] := (crt s).property.2
  have Z (s k : ℕ) (h : k ≤ s) : f s ≡ 0 [MOD g.val^k] :=
    ((A s).of_dvd (pow_dvd_pow _ (h.trans (Nat.le_succ _)))).trans
      (Nat.modEq_zero_iff_dvd.mpr (pow_dvd_pow _ h))
  refine ⟨f,r,?_,?_⟩
  · intro s l
    obtain ⟨p,q⟩ := exact_level (hs.gt g) (A s)
    refine ⟨p,?_,?_⟩
    · rw [hnorm,← Nat.modEq_and_modEq_iff_modEq_mul (co.pow_left _)]
      refine ⟨(Z s _ l).trans (Nat.modEq_zero_iff_dvd.mpr ?_).symm,
        (B s).of_dvd (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)⟩
      exact (padicValNat_dvd_iff_le_of_ne_one (hs.gt g).ne' hn.ne').mpr free
    · funext i
      by_cases h : i = g
      · subst i; rw [Function.update_self]; exact q
      rw [Function.update_of_ne h]
      symm
      apply frozen (k := ν n i + 1) (hs.gt i) hn p _ (Nat.lt_succ_self _)
      exact (B s).symm.of_dvd (dvd_mul_of_dvd_right
        (Finset.dvd_prod_of_mem (fun j : S => j.val ^ (ν n j + 1))
          (Finset.mem_erase.mpr ⟨h,Finset.mem_univ _⟩)) _)
  · intro s t ls lt
    apply Nat.ModEq.of_dvd dv
    rw [← Nat.modEq_and_modEq_iff_modEq_mul (cu.pow_left _)]
    exact ⟨(Z s _ ls).trans (Z t _ lt).symm,
      ((B s).trans (B t).symm).of_dvd (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)⟩
end I6B
