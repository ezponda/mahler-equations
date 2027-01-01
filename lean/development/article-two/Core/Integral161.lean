import Core.Main159
noncomputable section
namespace II161
open Polynomial
variable {F A ι : Type} [Field F] [CommRing A] [Algebra F A] [Fintype ι]
    {l : ℕ} [hp : Fact l.Prime] [CharP A l]

private theorem scalar (S : Subalgebra F A) (a : F) : IsIntegral S (algebraMap F A a) := by
  exact isIntegral_algebraMap (R := S) (x := algebraMap F S a)

private theorem flatten {J : Type} (s : Finset J) (c : J → F) (v : J → ι → F) (x : ι → A) :
    (∑ i ∈ s, algebraMap F A (c i) * ∑ j, algebraMap F A (v i j) * x j) =
    ∑ j, algebraMap F A (∑ i ∈ s, c i * v i j) * x j := by
  simp only [Finset.mul_sum,map_sum,Finset.sum_mul,map_mul,mul_assoc]
  rw [Finset.sum_comm]

omit [CharP A l] in
private theorem conclude (S : Subalgebra F A) (x : ι → A) (y : A)
    (v : ℕ → ι → F) (hv : ∀ n : ℕ, IsIntegral S (y^(l^n) - ∑ j, algebraMap F A (v n j) * x j)) :
    IsIntegral S y := by
  nontriviality A
  obtain ⟨s,c,hc,i,hi,ci⟩ := not_linearIndependent_iff.mp
    (Module.Finite.not_linearIndependent_of_infinite (R := F) v)
  let p : F[X] := ∑ n ∈ s, C (c n) * X^(l^n)
  have he : p.coeff (l^i) = c i := by
    simp only [p,finsetSum_coeff,coeff_C_mul_X_pow,
      (pow_right_strictMono₀ hp.out.one_lt).injective.eq_iff]
    simp [hi]
  have hn : p ≠ 0 := by intro e; rw [e,coeff_zero] at he; exact ci he.symm
  have hd : p.natDegree ≠ 0 := by
    intro e
    have hz := coeff_eq_zero_of_natDegree_lt (p := p) (n := l^i)
      (by rw [e]; exact pow_pos hp.out.pos _)
    exact ci (he.symm.trans hz)
  have val : IsIntegral S (aeval y p) := by
    have z := IsIntegral.sum (s := s) _ (fun n _ => (scalar S (c n)).mul (hv n))
    simp only [mul_sub,Finset.sum_sub_distrib] at z
    rw [flatten] at z
    have hz (j : ι) : ∑ i ∈ s, c i * v i j = 0 := by
      simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] using congrFun hc j
    simpa [hz,p] using z
  have hm := monic_mul_leadingCoeff_inv hn
  apply IsIntegral.of_aeval_monic (hm.map (algebraMap F S))
  · rw [hm.natDegree_map,natDegree_mul_C (inv_ne_zero (leadingCoeff_ne_zero.mpr hn))]
    exact hd
  · rw [aeval_map_algebraMap,map_mul,aeval_C]
    exact val.mul (scalar S _)

theorem block [DecidableEq ι] (S : Subalgebra F A) (M : Matrix ι ι F) (inv : IsUnit M)
    (a : F) (x : ι → A)
    (h : ∀ i, IsIntegral S (algebraMap F A a * x i + ∑ j, algebraMap F A (M i j) * x j ^ l))
    (i : ι) : IsIntegral S (x i) := by
  let w (k j : ι) := -(M⁻¹ k j * a)
  have lin (k : ι) : IsIntegral S (x k ^ l - ∑ j, algebraMap F A (w k j) * x j) := by
    have H := IsIntegral.sum (s := Finset.univ) _ (fun j _ => (scalar S (M⁻¹ k j)).mul (h j))
    simp only [mul_add,Finset.sum_add_distrib] at H
    rw [flatten Finset.univ (M⁻¹ k) (fun j r => M j r) (fun j => x j ^ l)] at H
    have E (j : ι) : ∑ r, M⁻¹ k r * M r j = if k = j then 1 else 0 := by
      rw [← Matrix.mul_apply, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det M).mp inv),
        Matrix.one_apply]
    simpa [E,apply_ite,w,mul_assoc,sub_eq_add_neg,add_comm] using H
  have iter (n : ℕ) : ∃ v : ι → F, IsIntegral S ((x i)^(l^n) - ∑ j, algebraMap F A (v j) * x j) := by
    induction n with
    | zero =>
      refine ⟨fun j => if i = j then 1 else 0, ?_⟩
      simp [apply_ite]
      exact isIntegral_zero
    | succ n ih =>
      obtain ⟨v,hv⟩ := ih
      refine ⟨fun j => ∑ r, v r ^ l * w r j, ?_⟩
      have z := hv.pow l
      rw [sub_pow_char,sum_pow_char] at z
      have H := IsIntegral.sum (s := Finset.univ) _ (fun j _ => (scalar S (v j ^ l)).mul (lin j))
      simp only [mul_sub,Finset.sum_sub_distrib] at H
      rw [flatten Finset.univ (fun j => v j ^ l) w x] at H
      simp only [mul_pow,← map_pow] at z
      rw [pow_succ, pow_mul]
      have hh := z.add H
      rw [sub_add_sub_cancel] at hh
      exact hh
  choose v hv using iter
  exact conclude S x (x i) v hv

end II161
