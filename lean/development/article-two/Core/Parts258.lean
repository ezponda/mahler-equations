import Core.Cancel257
namespace II258
open II249 Finset
variable {q a m : ℕ}
theorem recover (hq : 0 < q) (h : ∃ n : ℕ, a ∣ q^n)
    (hm : 0 < m) (hc : Nat.Coprime m q) : part q (m*a) = a := by
  obtain ⟨n,d⟩ := h
  have ha := Nat.pos_of_dvd_of_pos d (pow_pos hq n)
  have incl : a.primeFactors ⊆ q.primeFactors := by
    have H := Nat.primeFactors_mono (d.trans (pow_dvd_pow q (Nat.le_succ n))) (pow_ne_zero _ hq.ne')
    rwa [Nat.primeFactors_pow_succ] at H
  unfold part
  have e : ∀ p ∈ q.primeFactors, (m*a).factorization p = a.factorization p := by
    intro p hp
    have dn : ¬ p ∣ m := by
      intro hd
      exact (Nat.prime_of_mem_primeFactors hp).not_dvd_one
        (by simpa [hc.gcd_eq_one] using Nat.dvd_gcd hd (Nat.dvd_of_mem_primeFactors hp) : p ∣ 1)
    rw [Nat.factorization_mul hm.ne' ha.ne',Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd dn,zero_add]
  simp_rw [prod_congr rfl (fun p hp => congrArg (fun z : ℕ => p^z) (e p hp))]
  conv_rhs => rw [Nat.prod_primeFactors_pow_factorization ha.ne']
  symm
  apply prod_subset incl
  intro p _ hp
  simp [Finsupp.notMem_support_iff.mp (show p ∉ a.factorization.support from hp)]

open II106 II256 II257 II174
variable {k : Type} [Field k] [IsAlgClosed k] {l : ℕ} [Fact l.Prime] [CharP k l]
    [Algebra (ZMod l) k] [Algebra.IsAlgebraic (ZMod l) k]
    {I J : Type} {G : I → Type}
theorem tests53 (t : Data l q I G) (ht : tests k t) (hq : 2 ≤ q) (cq : q.Coprime l)
    (i : J → I) (a : J → ℕ) (ha : ∀ j, 0 < a j) (h : ∀ j, ∃ n : ℕ, a j ∣ q^n)
    (inj : ∀ j b, i j = i b → a j = a b → j = b)
    (cases53 : ((∀ j b, i j = i b) ∧ ∀ j b r, a j = a b * Q q^r → a j = a b) ∨
      ((∀ j, II252.good q (red k (t.A (i j)))) ∧ ∀ j, ¬ q ∣ a j)) :
    tests k (dilate t i a ha) := by
  have pos : 0 < q := by omega
  have hc (j : J) : Nat.Coprime (a j) l := by
    obtain ⟨n,d⟩ := h j
    exact (cq.pow_left n).of_dvd_left d
  have hn (j : J) : (a j : k) ≠ 0 := by
    rw [Ne,CharP.cast_eq_zero_iff k l]
    exact fun d => (Fact.out : l.Prime).not_dvd_one (by
      simpa [(hc j).gcd_eq_one] using Nat.dvd_gcd d (dvd_refl l))
  apply assemble t i a ha pos h hc ht
  · exact fun j => II257.one t i a ha ht pos j (hn j) (h j)
  intro j m b n hm hv ne r hr e
  have D : cob q (fun y : kˣ => divA t (i j) (m*a j) y - r * divA t (i b) (n*a b) y) := by
    simp only [site t i a ha ht j (hn j),site t i a ha ht b (hn b)] at e
    simp only [divA,
      Units.val_pow_eq_pow_val,← pow_mul,Nat.mul_comm (a j) m,Nat.mul_comm (a b) n] at e
    exact e
  have pm := Nat.mul_pos hm.1 (ha j)
  have pn := Nat.mul_pos hv.1 (ha b)
  have rm := recover pos (h j) hm.1 (Nat.coprime_mul_iff_right.mp hm.2).1
  have rn := recover pos (h b) hv.1 (Nat.coprime_mul_iff_right.mp hv.2).1
  have eq : a j = a b := by
    rcases cases53 with ⟨same,sep⟩|⟨good,nd⟩
    · rw [← same j b] at D
      have nz : ¬ cob q (⇑(rootsQ (red k (t.A (i j))))) := by
        have N := ht.2.1 (i j) 1 ⟨by decide,Nat.coprime_one_left _⟩
        rw [show (divA t (i j) 1 : kˣ → ℚ) = ⇑(rootsQ (red k (t.A (i j)))) by funext y; rw [divA,pow_one]; rfl] at N
        exact N
      have tor := II248.collision hq cq pm ((Nat.coprime_mul_iff_right.mp hm.2).2.mul_left (hc j))
        pn ((Nat.coprime_mul_iff_right.mp hv.2).2.mul_left (hc b)) _ nz r D
      have S : Separate q (m*a j) (n*a b) := by
        intro s E
        rw [rm,rn] at E ⊢
        exact E.elim (sep j b s) (fun u => (sep b j s u).symm)
      rw [← rm,← rn,II249.equal hq pm pn tor S]
    · have E := II252.collision (good j) (good b) (show (0:ℚ) < 1 by decide) hr pm pn hq cq
        (fun d => nd j ((Nat.coprime_mul_iff_right.mp hm.2).1.symm.dvd_of_dvd_mul_left d))
        (fun d => nd b ((Nat.coprime_mul_iff_right.mp hv.2).1.symm.dvd_of_dvd_mul_left d))
        (by simpa only [II252.div,one_mul,divA,Units.val_pow_eq_pow_val] using D)
      rwa [rm,rn] at E
  exact II257.two t i a ha ht pos j b (hn j) (h j) m n hm hv eq
    (fun E => ne (Prod.ext (inj j b (congrArg Prod.fst E) eq) (Prod.mk.inj E).2)) r hr e
end II258
