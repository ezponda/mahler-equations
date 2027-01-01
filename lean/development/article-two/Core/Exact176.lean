import Core.Forward176
import Core.Divisor176
noncomputable section
namespace II176
open II174 II106 II150 II155 Polynomial
variable {k : Type} [Field k] {l q : ℕ} [hp : Fact l.Prime] [CharP k l]
    {I : Type} {G : I → Type} (t : Data l q I G) (w : Setup k q)

def K1 : Prop :=
  ∀ (i : I) (m : ℕ) (j : I) (n : ℕ), valid l q m → valid l q n →
    ∀ f : O k, f ≠ 0 → ∀ γ : k, γ ≠ 0 → ∀ r s : ℕ,
    w.world.σ f/f = w.world.c γ *
      (weightAt w.world m (t.A i)^r / weightAt w.world n (t.A j)^s) →
    r = s ∧ (0 < r → (i,m) = (j,n))

theorem exactTest (an : ∀ i, red k (t.A i) ≠ 0) (cop : Nat.Coprime q l)
    (conv : ∀ R : RatFunc k, R ≠ 0 → cob q (fun y : kˣ => ord R y) →
       ∃ f : O k, f ≠ 0 ∧ ∃ γ : k, γ ≠ 0 ∧ w.σ f/f = w.world.c γ * II155.i k R) :
    R1 k t ↔ K1 t w := by
  refine ⟨fun h => forward t an w h cop,fun H => ?_⟩
  have lift (i : I) (m : ℕ) (j : I) (n : ℕ) (hm : valid l q m) (hn : valid l q n)
      (r s : ℕ) (h : cob q (fun y : kˣ => (r:ℚ)*divA t i m y - (s:ℚ)*divA t j n y)) :
      r = s ∧ (0 < r → (i,m) = (j,n)) := by
    let A := red k (t.A i)
    let B := red k (t.A j)
    let P := expand k m A
    let Q := expand k n B
    have anA : A ≠ 0 := an i
    have bn : B ≠ 0 := an j
    have pn : P ≠ 0 := (expand_ne_zero hm.1).mpr anA
    have dn : Q ≠ 0 := (expand_ne_zero hn.1).mpr bn
    have cast (a : ℕ) (ha : Nat.Coprime a l) : (a:k) ≠ 0 := by
      rw [Ne,CharP.cast_eq_zero_iff k l]
      exact hp.out.coprime_iff_not_dvd.mp ha.symm
    have rn : embed k (P^r) / embed k (Q^s) ≠ 0 :=
      div_ne_zero ((map_ne_zero_iff _ embInj).mpr (pow_ne_zero _ pn))
        ((map_ne_zero_iff _ embInj).mpr (pow_ne_zero _ dn))
    have c : cob q (fun y : kˣ => ord (embed k (P^r) / embed k (Q^s)) y) := by
      obtain ⟨u,hu⟩ := h
      refine ⟨u,fun y => ?_⟩
      rw [← hu y]; dsimp only; rw [ord_frac _ _ (pow_ne_zero _ pn) (pow_ne_zero _ dn),root_pow _ pn,root_pow _ dn]
      unfold P Q
      rw [root_expand _ anA _ y.ne_zero m (cast m (Nat.coprime_mul_iff_right.mp hm.2).2),
        root_expand _ bn _ y.ne_zero n (cast n (Nat.coprime_mul_iff_right.mp hn.2).2),
        Nat.cast_mul,Nat.cast_mul]
      rfl
    obtain ⟨f,hf,γ,hγ,e⟩ := conv _ rn c
    apply H i m j n hm hn f hf γ hγ r s
    unfold P Q at e
    rw [map_div₀,map_pow,map_pow,map_pow,map_pow,liftWeight w,liftWeight w] at e
    exact e
  constructor
  · intro i m hm h
    exact one_ne_zero (lift i m i m hm hm 1 0 (by simpa using h)).1
  · intro i m j n hm hn ne a ha h
    obtain ⟨u,hu⟩ := h
    apply ne
    apply (lift i m j n hm hn a.den a.num.toNat _).2 a.den_pos
    refine ⟨(a.den:ℚ) • u,fun y => ?_⟩
    have p : 0 ≤ a.num := Rat.num_nonneg.mpr ha.le
    have he : (a.num.toNat:ℚ) = (a.den:ℚ)*a := by
      rw [← Int.cast_natCast,Int.toNat_of_nonneg p,mul_comm]
      exact ((div_eq_iff (by exact_mod_cast a.den_ne_zero : (a.den:ℚ) ≠ 0)).mp a.num_div_den)
    rw [Finsupp.smul_apply,Finsupp.smul_apply,smul_eq_mul,smul_eq_mul,← mul_sub,← hu y,
      mul_sub,← mul_assoc,he]
end II176
