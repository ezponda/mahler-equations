import Core.Values
noncomputable section
namespace II107
open PowerSeries II105 II106
variable {K : Type} [Field K] [CharZero K] [Algebra K ℂ] {l q : ℕ} [Fact l.Prime]
    {I : Type} {G : I → Type} (t : Data l q I G)
theorem dcoprime (i : I) (d : ℕ) (hd : d ∈ alphabet t i) (hl : Nat.Coprime q l) :
    Nat.Coprime d q := by
  simp only [alphabet,Finset.mem_insert] at hd
  rcases hd with rfl|rfl|hd
  · exact Nat.coprime_one_left _
  · exact hl.symm
  · exact (Nat.coprime_mul_iff_right.mp (((t.ok i).2.2.2.1 d hd).2.1)).1

variable (N : I → Set (K × K)) (α : K) (F : ∀ b : Block N, G b.1 → Germ K)
theorem nextValue (h : ∀ b g, solves t b.1 b.2.val g (F b g)) (hq : 2 ≤ q)
    (hl : Nat.Coprime q l) (ha : ‖algebraMap K ℂ α‖ < 1)
    (H : ℕ) (b : Block N) (g : G b.1) (n : ℕ) (hn : 0 < n) (hc : Nat.Coprime n q)
    (d : ℕ) (hd : d ∈ alphabet t b.1) (r s i : ℕ) :
    atVal ((algebraMap K ℂ (α^(q^H*n)))^(q*d))
      (theta^[i] (hassePair r s (F b g)))
      (rowValue (shifted N b g (n*d) i r s) (valAt (q := q) N α F (H+1))) := by
  have big := letter t b.1 hq d hd
  have dp : 0 < d := Nat.pos_of_ne_zero (by intro e; simp [e] at big)
  have good : 0 < n*d ∧ Nat.Coprime (n*d) q := ⟨by positivity,hc.mul_left (dcoprime t _ d hd hl)⟩
  rw [shifted,dif_pos good,coordinateValue,map_pow,← pow_mul,
    show q^H*n*(q*d) = q^(H+1)*(n*d) by rw [pow_succ];ring]
  refine ⟨converges t _ _ _ _ (h b g) hq i r s ?_,?_⟩
  · rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) ha (by positivity)
  · simp only [ev,term,valAt,pow_mul]

set_option maxHeartbeats 1500000 in
theorem rowIdentity (h : ∀ b g, solves t b.1 b.2.val g (F b g)) (hq : 2 ≤ q)
    (hl : Nat.Coprime q l) (ha : ‖algebraMap K ℂ α‖ < 1)
    (H : ℕ) (z : Index q G N) :
    valAt N α F H z = rowValue (row t N α H z) (valAt N α F (H+1)) := by
  rcases z with ⟨⟨b,g,n,j,r,s⟩,hn,hc⟩
  change 0 < n at hn
  change Nat.Coprime n q at hc
  let y := α^(q^H*n)
  have hy : ‖algebraMap K ℂ y‖ < 1 := by
    unfold y; rw [map_pow,norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) ha (by positivity)
  let V := valAt (q := q) N α F (H+1)
  suffices hh : atVal (algebraMap K ℂ y) (theta^[j] (hassePair r s (F b g)))
      (rowValue (row t N α H ⟨⟨b,g,n,j,r,s⟩,hn,hc⟩) V) by
    simpa only [ev,term,valAt,y,map_pow,pow_mul,V] using hh.2
  rw [pairEq t _ _ _ _ (h b g),thetaAdd,thetaSum]
  simp only [row,sum_add_row,sum_rows]
  apply atVal.add
  · by_cases hr : r = 0 ∧ s = 0
    · simpa [rowValue,hr,y] using atInput t _ g y hy j
    · simp [hr,rowValue]; exact atVal.zero
  apply atVal.sum
  intro d hd
  have big := letter t b.1 hq d hd
  have nz : q*d ≠ 0 := by omega
  have next := nextValue t N α F h hq hl ha H b g n hn hc d hd
  have prod := fun (p : Polynomial K) (a c : ℕ) =>
    valProduct y p j (q*d) nz _ _ (next a c)
  rw [pairBranch,thetaAdd,thetaAdd]
  simp only [II106.subst,dif_pos nz,hasse_expandParameters,Finset.sum_add_distrib]
  apply atVal.add
  · apply atVal.add
    · simp only [scalar_row]; exact prod (weight t b.1 b.2.val d) r s
    · by_cases hr : d = l ∧ 0 < r
      · simp only [if_pos hr,scalar_row]; exact prod (liftP K (t.B b.1)) (r-1) s
      · simp [hr,rowValue]; exact atVal.zero
  · by_cases hs : d = 1 ∧ 0 < s
    · simp only [if_pos hs,scalar_row]; exact prod (liftP K (t.D b.1)) r (s-1)
    · simp [hs,rowValue]; exact atVal.zero
