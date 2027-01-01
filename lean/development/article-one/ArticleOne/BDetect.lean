import ArticleOne.BSection
noncomputable section
namespace I6B
open ArticleI PowerSeries
variable {S : Alphabet} {M b D Q j h : ℕ} {e : S → ℕ} {I : Type} [Fintype I]

def Low (h : ℕ) (f : PowerSeries K) := ∀ n, h < n → coeff n f = 0

theorem sect_low {f : PowerSeries K} (l : Low h f) (hj : h < j) :
    sect Q j f = 0 := by
  apply PowerSeries.ext; intro n
  rw [sect_coeff,map_zero]
  exact l _ (by omega)

theorem sect_clear (hj : j < Q) (f : PowerSeries K) (d M : ℕ) :
    sect Q j ((1-X^(Q*M))^d * f) = (1-X^M)^d * sect Q j f := by
  have E := sect_mul hj ((1-X^M)^d) f
  rwa [map_pow,map_sub,map_one,map_pow,expand_X,← pow_mul] at E

theorem clear_ne (hm : 0 < M) (d : ℕ) : ((1-X^M)^d : PowerSeries K) ≠ 0 := by
  apply pow_ne_zero
  intro h
  have := congrArg constantCoeff h
  simp [zero_pow hm.ne'] at this

def gradientSeries (a : I → Weight S M b D) (c : ℕ → I → K) (h Q : ℕ) : PowerSeries K :=
  ∑ r ∈ Finset.range (h+1), ∑ i, C (c r i) * (X^r * mk (cut Q (a i).seq))

theorem gradient_coeff (a : I → Weight S M b D) (c : ℕ → I → K) {N : ℕ} (hn : h < N) :
    coeff N (gradientSeries a c h Q) = convolution a c h Q N := by
  rw [gradientSeries,map_sum,convolution]
  apply Finset.sum_congr rfl
  intro r hr
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  have := Finset.mem_range.mp hr
  rw [coeff_C_mul,coeff_X_pow_mul',ite_eq_left (by omega),coeff_mk]

theorem detected (a : I → Weight S M b D) (hs : Bases S) (norm : Normal S M e)
    (g : S) (one : ∀ i : S, i = g) (hi : Independent fun i => (a i).seq)
    (c : ℕ → I → K) {i : ℕ} (le : i ≤ h) (nz : ∃ l, c i l ≠ 0) :
    ∃ s j : ℕ, e g ≤ s ∧ h < g.val^s ∧ g.val^s ≤ g.val*(h+1)*M ∧
      h < j ∧ j < g.val^(s+b*(D+1)) ∧
      ∀ d : ℕ, ∀ P : PowerSeries K, Low h P →
        let L := g.val^(s+b*(D+1))
        sect L j ((1-X^(L*M))^d * (P + gradientSeries a c h L)) ≠ 0 ∧
        sect L j ((1-X^(L*M))^d * P) = 0 := by
  obtain ⟨s,se,l,u,N,gap,ne⟩ := gradient a hs norm g one hi c le nz
  let L := g.val^(s+b*(D+1))
  have p : 0 < L := pow_pos (lt_trans Nat.zero_lt_one (hs.gt g)) _
  have j := Nat.mod_lt N p
  refine ⟨s,N%L,se,l,u,gap,j,?_⟩
  intro d P low
  have hn := gap.trans_le (Nat.mod_le N L)
  have non : sect L (N%L) (gradientSeries a c h L) ≠ 0 := by
    apply sect_detect (n := N)
    rw [gradient_coeff a c hn]
    exact ne
  obtain ⟨i,_⟩ := nz
  dsimp only
  rw [sect_clear j,sect_clear j,map_add,sect_low low gap,zero_add,mul_zero]
  exact ⟨mul_ne_zero (clear_ne (a i).indexPos _) non,rfl⟩
end I6B
