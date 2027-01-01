import Core.Return166

namespace II168
open MvPolynomial
variable {J : Type} [LinearOrder J]

def initial (j : J) : Option (Set.Iio j) → J := fun o => o.elim j Subtype.val

theorem initial_inj (j : J) : Function.Injective (initial j) := by
  rintro (_|a) (_|b)
  · exact fun _ => rfl
  · exact fun e => (b.property.ne e.symm).elim
  · exact fun e => (a.property.ne e).elim
  · exact fun e => congrArg some (Subtype.ext e)

theorem initial_le (j : J) (a : Option (Set.Iio j)) : initial j a ≤ j := by
  cases a with
  | none => exact le_rfl
  | some a => exact a.property.le

theorem initial_mem {i j : J} (h : i ≤ j) : ∃ a, initial j a = i := by
  rcases h.eq_or_lt with rfl|e
  · exact ⟨none,rfl⟩
  · exact ⟨some ⟨i,e⟩,rfl⟩

variable {Ω E : Type} [Field Ω] [Field E] (ι : Ω →+* E) (x : J → E)
private theorem restrictDep {I : Type} (r : I → J) (inj : Function.Injective r)
    (dep : ∃ P, P ≠ 0 ∧ MvPolynomial.eval₂Hom ι (x ∘ r) P = 0)
    (j : J) (le : ∀ i, r i ≤ j) :
    ∃ P, P ≠ 0 ∧ MvPolynomial.eval₂Hom ι (x ∘ initial j) P = 0 := by
  choose t ht using fun i => initial_mem (le i)
  have he : Function.Injective t := fun i k e => inj ((ht i).symm.trans
    ((congrArg (initial j) e).trans (ht k)))
  obtain ⟨P,hP,h⟩ := dep
  refine ⟨rename t P,fun e => hP (rename_injective t he (e.trans (map_zero _).symm)),?_⟩
  rw [eval₂Hom_rename]
  have eq : (x ∘ initial j) ∘ t = x ∘ r := funext fun i => congrArg x (ht i)
  rw [eq,h]

private theorem depNonempty {I : Type} (r : I → E)
    (dep : ∃ P, P ≠ 0 ∧ MvPolynomial.eval₂Hom ι r P = 0) : Nonempty I := by
  by_contra! h
  obtain ⟨P,hP,h⟩ := dep
  have E (Q : MvPolynomial I Ω) : ∃ c, Q = C c := by
    induction Q using MvPolynomial.induction_on with
    | C a => exact ⟨a,rfl⟩
    | add p q hp hq =>
      obtain ⟨a,rfl⟩ := hp
      obtain ⟨b,rfl⟩ := hq
      exact ⟨a+b,(map_add _ _ _).symm⟩
    | mul_X p i _ => exact isEmptyElim i
  obtain ⟨c,rfl⟩ := E P
  rw [eval₂Hom_C] at h
  exact hP (by rw [ι.injective (h.trans (map_zero ι).symm),map_zero])

theorem first [Fintype J] (dep : ∃ P, P ≠ 0 ∧ MvPolynomial.eval₂Hom ι x P = 0) :
    ∃ j : J, Function.Injective (MvPolynomial.eval₂Hom ι (x ∘ (Subtype.val : Set.Iio j → J))) ∧
      ∃ P, P ≠ 0 ∧ MvPolynomial.eval₂Hom ι (x ∘ initial j) P = 0 := by
  classical
  let S := Finset.univ.filter (fun j => ∃ P, P ≠ 0 ∧ MvPolynomial.eval₂Hom ι (x ∘ initial j) P = 0)
  have ne : S.Nonempty := by
    have := depNonempty ι x dep
    let m := (Finset.univ : Finset J).max' Finset.univ_nonempty
    refine ⟨m,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩⟩
    exact restrictDep ι x id Function.injective_id dep m (fun i => Finset.le_max' _ _ (Finset.mem_univ i))
  let j := S.min' ne
  refine ⟨j,?_,(Finset.mem_filter.mp (S.min'_mem ne)).2⟩
  intro P Q e
  by_contra hn
  have D : ∃ U, U ≠ 0 ∧ MvPolynomial.eval₂Hom ι (x ∘ (Subtype.val : Set.Iio j → J)) U = 0 :=
    ⟨P-Q,sub_ne_zero.mpr hn,by rw [map_sub,e,sub_self]⟩
  have := depNonempty ι _ D
  let k := (Finset.univ : Finset (Set.Iio j)).max' Finset.univ_nonempty
  have hk : k.val ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    restrictDep ι x Subtype.val Subtype.val_injective D k.val
      (fun i => show i ≤ k from Finset.le_max' _ _ (Finset.mem_univ i))⟩
  exact k.property.not_ge (S.min'_le k.val hk)

end II168
