import ArticleOne.BGradient
noncomputable section
namespace I6B
open ArticleI PowerSeries
variable {R : Type} [CommRing R] {Q j : ℕ}

def sect (Q j : ℕ) : PowerSeries R →+ PowerSeries R where
  toFun f := mk (fun n => coeff (j+Q*n) f)
  map_zero' := by ext; simp
  map_add' := by intros; ext; simp

@[simp] theorem sect_coeff (f : PowerSeries R) (n : ℕ) :
    coeff n (sect Q j f) = coeff (j+Q*n) f := by simp [sect]

theorem sect_mul (hj : j < Q) (f g : PowerSeries R) :
    sect Q j (expand Q (by omega) f * g) = f * sect Q j g := by
  have hq : 0 < Q := by omega
  apply PowerSeries.ext; intro n
  rw [sect_coeff,coeff_mul,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  let F := (Finset.range n.succ).image (Q * ·)
  have sub : F ⊆ Finset.range (j+Q*n).succ := by
    intro x hx
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le ((Nat.mul_le_mul_left _
      (Nat.le_of_lt_succ (Finset.mem_range.mp hk))).trans (Nat.le_add_left _ _)))
  rw [← Finset.sum_subset sub,Finset.sum_image (show Set.InjOn (Q * ·) _ from
    fun _ _ _ _ e => Nat.eq_of_mul_eq_mul_left hq e)]
  · apply Finset.sum_congr rfl
    intro k hk
    have le := Nat.mul_le_mul_left Q (Nat.le_of_lt_succ (Finset.mem_range.mp hk))
    simp only [coeff_expand, ite_eq_left (dvd_mul_right Q k),Nat.mul_div_cancel_left _ hq,
      sect_coeff,Nat.mul_sub,Nat.add_sub_assoc le]
  · intro x hx out
    simp only [coeff_expand]
    have nd : ¬ Q ∣ x := by
      rintro ⟨k,rfl⟩
      apply out
      refine Finset.mem_image.mpr ⟨k,Finset.mem_range.mpr ?_,rfl⟩
      by_contra! h
      have l := Nat.mul_le_mul_left Q h
      rw [Nat.mul_succ] at l
      have := Finset.mem_range.mp hx
      omega
    simp [nd]

theorem sect_detect {f : PowerSeries R} {n : ℕ} (h : coeff n f ≠ 0) :
    sect Q (n%Q) f ≠ 0 := by
  intro e
  apply h
  simpa only [sect_coeff,Nat.mod_add_div,map_zero] using congrArg (coeff (n/Q)) e

theorem sect_bound {f : PowerSeries R} {n : ℕ} (hj : j < Q)
    (h : coeff n (sect Q j f) ≠ 0) :
    f.order + 1 ≤ (↑(Q*(n+1)) : ℕ∞) := by
  rw [sect_coeff] at h
  apply le_trans (add_le_add_left (order_le _ h) 1)
  rw [Nat.mul_succ]
  exact_mod_cast (show j+Q*n+1 ≤ Q*n+Q by omega)

theorem clear_period {T : ℕ} {u : ℕ → K} (h : HasPeriod T u)
    {n : ℕ} (hn : T < n) :
    coeff n (mk u * (1-X^T)) = 0 := by
  rw [mul_sub,mul_one,map_sub,coeff_mul_X_pow',ite_eq_left hn.le,coeff_mk,coeff_mk,sub_eq_zero]
  apply h _ _ (by omega) (by omega)
  have E : n-T+T ≡ n-T [MOD T] := Nat.add_modEq_right
  rwa [Nat.sub_add_cancel hn.le] at E

theorem split_series {S : Alphabet} {M b D : ℕ} (a : Weight S M b D)
    (hs : Bases S) (g : S) (one : ∀ i : S, i = g) (k : ℕ) :
    mk a.seq = mk (cut (g.val^k) a.seq) +
      expand (g.val^k) (pow_ne_zero _ (by have := hs.gt g; omega))
        (mk (a.extract (fun _ => k)).seq) := by
  apply PowerSeries.ext; intro n
  rw [map_add,coeff_expand,coeff_mk,coeff_mk,coeff_mk]
  exact congrFun (extract_one a hs g one k) n
end I6B
