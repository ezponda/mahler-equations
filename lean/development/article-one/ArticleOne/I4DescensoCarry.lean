import ArticleOne.I4DescensoPolynomial
namespace I4Descenso
open ArticleI ArticleI.Manuscript Finset PowerSeries
noncomputable section
variable {S : Alphabet} {budget R : ℕ} {I : Type} [DecidableEq I]

theorem carry (hs : PrimeSet S) (cat : Catalogue S budget R)
    (a : S →₀ ℕ) (pad : S → ℕ) (near : S ↪ I) (box : I → ℕ)
    (A : Finset I) (count : A.card ≤ R)
    (nearBox : ∀ p : S, box (near p) = nearWindowBox S a p pad)
    (present : ∀ p : S, near p ∈ A → 0 < a p)
    (pos : ∀ k ∈ A, 0 < box k) (f : ℕ) (fp : 0 < f)
    (deficient : ∀ k ∈ A, k ∉ Set.range near → ∃ p : S,
      (box k).factorization p.val+f.factorization p.val+R < a p)
    (n : ℕ) (dv : index S a ∣ f*n)
    (nz : coeff n (∏ k ∈ A, W (cat.P (box k)) (box k)) ≠ 0) :
    ∃ (T : Finset S) (e : S → ℕ), (∀ p ∈ T, near p ∈ A ∧ 0 < a p ∧ ¬ p.val ∣ e p ∧ p.val ∣ f) ∧
      n = ∑ p ∈ T, e p * nearWindowBox S a p pad := by
  obtain ⟨d,total,nonzero⟩ := extract _ _ _ nz
  let active := A.filter fun k => d k ≠ 0
  let e := fun k => d k / box k
  have sub : active ⊆ A := filter_subset _ _
  have read (k) (hk : k ∈ active) : e k * box k = d k :=
    Nat.div_mul_cancel (Wsupport (nonzero k (sub hk))).1
  have sum : ∑ k ∈ active, e k * box k = n := by
    rw [sum_congr rfl read]
    exact (sum_subset sub (fun k hk neg => by
      by_contra ne
      exact neg (mem_filter.mpr ⟨hk,ne⟩))).trans total
  have supp (k) (hk : k ∈ active) : e k ∈ (cat.P (box k)).support ∧ e k ≠ 0 := by
    have h := nonzero k (sub hk)
    have dvd := (Wsupport h).1
    rw [W,coeff_mk] at h
    simp only [dvd,ite_true] at h
    refine ⟨Polynomial.mem_support_iff.mpr (by unfold e; exact_mod_cast h),?_⟩
    intro z
    exact (mem_filter.mp hk).2 (by rw [← read k hk,z,zero_mul])
  obtain ⟨T,eq,pr,bal⟩ := labelledNearCarries hs a pad R f fp near active
    ((card_le_card sub).trans count) box e (fun k => cat.P (box k)) nearBox
    (fun p h => present p (sub h)) (fun k h => pos k (sub h)) supp
    (fun p k h j hj ne => (cat.good _ (pos k (sub h))).2.2.2.1 j hj ne p p.property)
    (fun k h => deficient k (sub h)) (by rwa [sum])
  exact ⟨T,fun p => e (near p),fun p hp => ⟨sub (by rw [← eq]; exact mem_map_of_mem near hp),pr p hp⟩,sum.symm.trans bal⟩

theorem filterAtQ (hs : PrimeSet S) (cat : Catalogue S budget R)
    (a : S →₀ ℕ) (pad : S → ℕ) (near : S ↪ I) (box : I → ℕ)
    (A : Finset I) (count : A.card ≤ R)
    (nearBox : ∀ p : S, box (near p) = nearWindowBox S a p pad)
    (present : ∀ p : S, near p ∈ A → 0 < a p)
    (pos : ∀ k ∈ A, 0 < box k)
    (deficient : ∀ k ∈ A, k ∉ Set.range near → ∃ p : S,
      (box k).factorization p.val+R < a p) :
    coeff (index S a) (∏ k ∈ A, W (cat.P (box k)) (box k)) = 0 := by
  by_contra nz
  obtain ⟨T,e,h,eq⟩ := carry hs cat a pad near box A count nearBox present pos 1
    (by decide) (by simpa using deficient) _ (by simp) nz
  have em : T = ∅ := eq_empty_iff_forall_notMem.mpr fun p hp =>
    (hs p p.property).not_dvd_one (h p hp).2.2.2
  rw [em,sum_empty] at eq
  exact (indexPos hs a).ne' eq

end
end I4Descenso
