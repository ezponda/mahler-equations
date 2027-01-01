import Core.Return166
import Core.Dense135
namespace II168
open Polynomial
variable {R : Type} [CommRing R] [IsDomain R] {E : Type} [Field E]

theorem equation [UniqueFactorizationMonoid (Polynomial R)]
    (ev : Polynomial R →+* E) (inj : Function.Injective (ev.comp Polynomial.C))
    (dep : ∃ P, P ≠ 0 ∧ ev P = 0) :
    ∃ P : Polynomial R, Prime P ∧ 0 < P.natDegree ∧ ∀ Q, ev Q = 0 ↔ P ∣ Q := by
  have ex : ∃ P, Prime P ∧ ev P = 0 := by
    obtain ⟨P,hP,h⟩ := dep
    induction P using UniqueFactorizationMonoid.induction_on_prime with
    | h₁ => exact (hP rfl).elim
    | h₂ x hx => exact ((hx.map ev).ne_zero h).elim
    | h₃ a p ha hp ih =>
      rw [map_mul,mul_eq_zero] at h
      exact h.elim (fun e => ⟨p,hp,e⟩) (ih ha)
  obtain ⟨P,hp,e⟩ := ex
  have dense (c : R) (h : C c ∈ RingHom.ker ev) : c = 0 := by
    apply inj
    rw [map_zero]
    exact h
  refine ⟨P,hp,?_,?_⟩
  · by_contra! h
    have eq := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero h)
    rw [eq] at e
    exact hp.ne_zero (eq.trans (by rw [dense _ e,map_zero]))
  · intro Q
    rw [← RingHom.mem_ker]
    exact ⟨II135.unique _ dense P hp e Q,fun h => (RingHom.ker ev).mem_of_dvd h e⟩

omit [IsDomain R] in
theorem shifted (ev : Polynomial R →+* E) (P : Polynomial R) (pr : Prime P)
    (ker : ∀ Q, ev Q = 0 ↔ P ∣ Q) (T : Polynomial R ≃+* Polynomial R) :
    Prime (T.symm P) ∧ ∀ Q, ev (T Q) = 0 ↔ T.symm P ∣ Q := by
  refine ⟨(MulEquiv.prime_iff T.symm).mpr pr,fun Q => ?_⟩
  rw [ker,← map_dvd_iff T.symm,T.symm_apply_apply]
end II168
