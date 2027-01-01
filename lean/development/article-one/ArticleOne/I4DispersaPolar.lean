import ArticleOne.I4Dispersa
noncomputable section
namespace I4Dispersa
open Finset
open Polynomial
variable {k ι : Type} [Field k] {j N : ℕ}

def polar (u : Fin j → ι) (V : Fin j → ι → k) : k :=
  (j.factorial : k)⁻¹ * ∑ e : Equiv.Perm (Fin j), ∏ i, V (e i) (u i)

theorem factorialNZ (k : Type) [Field k] (p : ℕ) [CharP k p] (hp : p.Prime)
    (lt : j < p) : (j.factorial : k) ≠ 0 := by
  rw [Ne,CharP.cast_eq_zero_iff k p,hp.dvd_factorial]
  exact lt.not_ge

theorem diagonal (u : Fin j → ι) (v : ι → k) (h : (j.factorial : k) ≠ 0) :
    polar u (fun _ => v) = ∏ i, v (u i) := by
  simp [polar,Fintype.card_perm,h]

theorem symmetric (u : Fin j → ι) (V : Fin j → ι → k) (s : Equiv.Perm (Fin j)) :
    polar u (V ∘ s) = polar u V := by
  unfold polar
  congr 1
  exact Fintype.sum_equiv (Equiv.mulLeft s) _ _ (fun e => rfl)

def bag (x : Fin j → Fin N) : Multiset ℕ := univ.val.map (fun i => (x i).val)

theorem orbit {x y : Fin j → Fin N} (eq : bag x = bag y) :
    ∃ s : Equiv.Perm (Fin j), y = x ∘ s := by
  have card (b : Fin N) :
      Fintype.card {i // y i = b} = Fintype.card {i // x i = b} := by
    have h := congrArg (Multiset.count b.val) eq
    simp only [bag,Multiset.count_map] at h
    simpa [Fintype.card_subtype,Fin.val_inj,Finset.card,Finset.filter_val,eq_comm] using h.symm
  let e (b) := Fintype.equivOfCardEq (card b)
  let s := (Equiv.sigmaFiberEquiv y).symm.trans
    ((Equiv.sigmaCongrRight e).trans (Equiv.sigmaFiberEquiv x))
  exact ⟨s,funext fun i => (e (y i) ⟨i,rfl⟩).property.symm⟩

def truncG (v : Fin N → ι → k) (a : ι) : Polynomial k :=
  ∑ n, C (v n a) * X^n.val

theorem ordered (u : Fin j → ι) (v : Fin N → ι → k) :
    (∏ i, truncG v (u i)) =
    ∑ x : Fin j → Fin N, C (∏ i, v (x i) (u i)) * X^(bag x).sum := by
  unfold truncG
  rw [Fintype.prod_sum]
  apply sum_congr rfl
  intro x _
  rw [prod_mul_distrib,← map_prod,Finset.prod_pow_eq_pow_sum]
  rfl
theorem bag_perm (x : Fin j → Fin N) (s : Equiv.Perm (Fin j)) : bag (x ∘ s) = bag x := by
  unfold bag
  have e := Finset.map_univ_equiv s
  have h := congrArg (fun t : Finset (Fin j) => t.val.map (fun i => (x i).val)) e
  change (univ.val.map s).map (fun i => (x i).val) = _ at h
  rw [Multiset.map_map] at h
  exact h

theorem polarized (u : Fin j → ι) (v : Fin N → ι → k) (h : (j.factorial : k) ≠ 0) :
    (∏ i, truncG v (u i)) =
    ∑ x : Fin j → Fin N, C (polar u (v ∘ x)) * X^(bag x).sum := by
  have each (s : Equiv.Perm (Fin j)) :
      ∑ x : Fin j → Fin N, C (∏ i, v (x (s i)) (u i)) * X^(bag x).sum =
        ∏ i, truncG v (u i) := by
    rw [ordered]
    apply Fintype.sum_equiv (s.symm.arrowCongr (Equiv.refl (Fin N)))
    intro x
    change _ = C (∏ i, v (x (s i)) (u i)) * X^(bag (x ∘ s)).sum
    rw [bag_perm]
  simp only [polar,map_mul,map_sum,Function.comp_apply,mul_assoc,Finset.sum_mul]
  rw [← Finset.mul_sum,Finset.sum_comm]
  simp only [each,sum_const,card_univ,Fintype.card_perm,Fintype.card_fin,nsmul_eq_mul]
  rw [← mul_assoc,← map_natCast C,← map_mul,inv_mul_cancel₀ h,map_one,one_mul]
def fiber (j N : ℕ) (m : Multiset ℕ) := univ.filter (fun x : Fin j → Fin N => bag x = m)

theorem divides (x : Fin j → Fin N) : (fiber j N (bag x)).card ∣ j.factorial := by
  let f (s : Equiv.Perm (Fin j)) := x ∘ s
  let T (y : Fin j → Fin N) := univ.filter (fun s => f s = y)
  have same (y) (hy : y ∈ fiber j N (bag x)) : (T y).card = (T x).card := by
    obtain ⟨s,rfl⟩ := orbit (mem_filter.mp hy).2.symm
    symm
    apply Finset.card_equiv (Equiv.mulRight s)
    intro e
    simp only [T,mem_filter,mem_univ,true_and]
    change f e = x ↔ f e ∘ s = x ∘ s
    exact ⟨fun h => by rw [h],fun h => s.surjective.injective_comp_right h⟩
  have maps : ∀ s ∈ univ, f s ∈ fiber j N (bag x) :=
    fun s _ => mem_filter.mpr ⟨mem_univ _,bag_perm x s⟩
  have e := sum_fiberwise_of_maps_to maps (fun _ => (1 : ℕ))
  simp only [sum_const,smul_eq_mul,mul_one,card_univ,Fintype.card_perm,Fintype.card_fin] at e
  refine ⟨(T x).card,?_⟩
  rw [← e,← smul_eq_mul,← sum_const]
  exact sum_congr rfl same
theorem multiplicity (x : Fin j → Fin N) (h : (j.factorial : k) ≠ 0) :
    ((fiber j N (bag x)).card : k) ≠ 0 := by
  obtain ⟨a,ha⟩ := divides x
  intro e
  apply h
  rw [ha,Nat.cast_mul,e,zero_mul]

def bags (j N : ℕ) := univ.image (@bag j N)
def weightBag (u : Fin j → ι) (v : Fin N → ι → k) (m : Multiset ℕ) :=
  ∑ x ∈ fiber j N m, polar u (v ∘ x)

theorem weight_eq (u : Fin j → ι) (v : Fin N → ι → k) (x : Fin j → Fin N) :
    weightBag u v (bag x) = ((fiber j N (bag x)).card : k) * polar u (v ∘ x) := by
  rw [← nsmul_eq_mul,← sum_const]
  apply sum_congr rfl
  intro y hy
  obtain ⟨s,rfl⟩ := orbit (mem_filter.mp hy).2.symm
  exact symmetric u (v ∘ x) s

theorem grouped (u : Fin j → ι) (v : Fin N → ι → k) (h : (j.factorial : k) ≠ 0) :
    (∏ i, truncG v (u i)) =
    ∑ m ∈ bags j N, C (weightBag u v m) * X^m.sum := by
  rw [polarized u v h,← sum_fiberwise_of_maps_to
    (show ∀ x ∈ univ, @bag j N x ∈ bags j N from fun x hx => mem_image_of_mem _ hx)]
  apply sum_congr rfl
  intro m _
  rw [weightBag,map_sum,Finset.sum_mul]
  apply sum_congr rfl
  intro x hx
  rw [(mem_filter.mp hx).2]
end I4Dispersa
