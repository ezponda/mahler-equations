import Core.Full174
namespace II174
open II106 II150 II155
variable {C Γ I Ω E : Type} [Field C] [Field Ω] [Field E] [LinearOrderedCommGroupWithZero Γ]
    {l q : ℕ} [hp : Fact l.Prime] {G : I → Type}
def Printed21 (t : Data l q I G) (w : World C Ω E) (ν : Valuation Ω Γ) : Prop :=
  w.exponent = q ∧ (∀ i m, valid l q m → weightAt w m (t.A i) ≠ 0 ∧
    weightAt w m (t.B i) ≠ 0 ∧ weightAt w m (t.D i) ≠ 0) ∧
  (∀ i m k n, valid l q m → valid l q n → ∀ f : Ω, f ≠ 0 →
    ∀ γ : C, γ ≠ 0 → ∀ r s : ℕ,
    w.σ f/f = w.c γ * (weightAt w m (t.A i)^r / weightAt w n (t.A k)^s) →
    r = s ∧ (0 < r → (i,m) = (k,n))) ∧
  ∀ i m, valid l q m →
    let a := weightAt w m (t.A i)
    let b := weightAt w m (t.B i)
    let d := weightAt w m (t.D i)
    let δ := (Polynomial.X * (red C (t.A i)).derivative).eval₂ w.c (w.x^m) / a
    (¬ ∃ u v : Ω, w.σ u-u = d/a ∧ w.σ v-a^(l-1)*v = b/a*(u-(w.σ u)^l)) ∧
    (∀ n : Fin l, ¬ ∃ f : Ω, (q : Ω)*w.σ f-f = δ + n.val) ∧
    (∀ S : Finset (G i), ∀ r : G i → C, (∃ g ∈ S, r g ≠ 0) →
      ¬ ∃ f : Ω, ν f < 1 ∧ f =
        (∑ g ∈ S, w.c (r g) * weightAt w m (t.p i g) /
          (1 - (w.x^m)^(t.a i g))^(t.b i g)) + a*w.σ f + b*(w.σ f)^l)

variable [IsAlgClosed C]
theorem lemma22 (w : Setup C q) (unitq : (q:C) ≠ 0) (m : ℕ) (hm : 0 < m) :
    StableTwo w m hm ∧
    ∀ f : O C, (letI := (rho w m hm).toAlgebra
       f ∈ IntermediateField.adjoin (RatFunc C) ({w.σ f} : Set (O C))) →
       Laurent.represented w m hm f → ∃ z, rho w m hm z = f := by
  have st := stableOfCurve w m hm (curve174 w.a.pos unitq)
  exact ⟨st,Laurent.descent w m hm st⟩

theorem printed21 [CharP C l] (t : Data l q I G) (w : Setup C q) (cop : Nat.Coprime q l)
    (test : II106.tests C t) (v : Valuation (O C) Γ)
    (hc : ∀ c : C, c ≠ 0 → v (w.world.c c) = 1)
    (hx : v w.world.x < 1) : Printed21 t w.world v := by
  have H := prop21 t w.a.pos cop test w
  refine ⟨H.1,H.2.1,H.2.2.1,?_⟩
  intro i m hm
  have h := H.2.2.2 i m hm
  exact ⟨h.1,h.2.1,fullK3 t w cop test v hc hx i m hm⟩
end II174
