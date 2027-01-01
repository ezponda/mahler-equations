import Core.Return166
namespace II168

theorem pureLift {G Ω : Type} [AddCommGroup G] [Field Ω] [IsAlgClosed Ω]
    {l : ℕ} [Fact l.Prime] [CharP Ω l] (F : G →+ G) (V : AddSubgroup G)
    (p : V →+ Ω) (σ : Ω ≃+* Ω) (a b : Ω) (ha : a ≠ 0) (hb : b ≠ 0)
    (lift : ∀ x : V, ∀ y : Ω, a*σ y + b*(σ y)^l = p x →
      ∃ z : V, p z = y ∧ F z.val = x.val) (n : ℕ) :
    ∃ f : Fin (l^n) → V, (∀ i, F^[n] (f i).val = 0) ∧ Function.Injective (fun i => p (f i)) := by
  classical
  induction n with
  | zero =>
    rw [pow_zero]
    exact ⟨fun _ => 0,fun _ => rfl,fun _ _ _ => Subsingleton.elim _ _⟩
  | succ n ih =>
    obtain ⟨f,hf,inj⟩ := ih
    choose S card spec using fun i => II164.linearized (l:=l) a b ha hb (p (f i))
    let e (i : Fin (l^n)) : Fin l ≃ ↥(S i) :=
      Fintype.equivOfCardEq (by simp [card])
    let y (i : Fin (l^n)) (k : Fin l) := σ.symm (e i k).val
    have eq (i k) : a*σ (y i k) + b*(σ (y i k))^l = p (f i) := by
      simpa only [y,RingEquiv.apply_symm_apply] using (spec i _).mp (e i k).property
    choose z hz step using fun i k => lift (f i) (y i k) (eq i k)
    rw [pow_succ]
    let E : Fin (l^n*l) ≃ Fin (l^n) × Fin l := finProdFinEquiv.symm
    refine ⟨fun i => z (E i).1 (E i).2,fun i => ?_,?_⟩
    · rw [Function.iterate_succ_apply,step,hf]
    have unique (i j : Fin (l^n) × Fin l) (h : y i.1 i.2 = y j.1 j.2) : i = j := by
      obtain ⟨i,k⟩ := i
      obtain ⟨j,r⟩ := j
      change y i k = y j r at h
      have u : i = j := inj (by
        change p (f i) = p (f j)
        rw [← eq i k,← eq j r,h])
      subst j
      have v : k = r := (e i).injective (Subtype.ext (σ.symm.injective h))
      rw [v]
    intro i j h
    apply E.injective
    apply unique
    simpa only [hz] using h
end II168
