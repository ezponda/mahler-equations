import Core.Eval159

namespace II159
open II150 II119
variable {K L : Type} [Field K] [NormedField L]
    {l : ℕ} [hp : Fact l.Prime] [NormedAlgebra ℚ_[l] L]
    {j : K →+* L} {I : Type} {G : I → Type}
    {s : Columns l j G} {i : Fin s.count}
    {A B : Type} [CommRing A] [CommRing B]

theorem natural (r : Row l j s i) (f : PowerSeries (base l j) →+* WittVector l A)
    (y : Fin s.dim → A) (φ : A →+* B) :
    WittVector.map φ (r.run f y) = r.run ((WittVector.map φ).comp f) (φ ∘ y) := by
  have hv (k : Fin s.count) : WittVector.map φ (vec s y k) = vec s (φ ∘ y) k := by
    ext n
    simp only [WittVector.map_coeff,vec,WittVector.coeff_mk,Function.comp_apply]
    split <;> simp
  have hf (x : WittVector l A) : WittVector.map φ (WittVector.frobenius x) =
      WittVector.frobenius (WittVector.map φ x) := by
    ext n
    simp only [WittVector.map_coeff,WittVector.coeff_frobenius]
    rw [MvPolynomial.map_aeval]
    exact MvPolynomial.eval₂Hom_congr (Subsingleton.elim _ (algebraMap ℤ B))
      (show (fun i => φ (x.coeff i)) = (WittVector.map φ x).coeff by funext i; simp) rfl
  simp only [Row.run,map_add,map_sum,map_mul,map_natCast,RingHom.comp_apply,apply_ite
    (WittVector.map φ),hf,hv]

theorem specialize {C : Type} [Field C] {n} (p : II150.TestPoly C n)
    (y : Fin n → PowerSeries C) :
    MvPolynomial.eval y (toPoly C n p) = II105.germ y p := by
  unfold II105.germ
  induction p using MvPolynomial.induction_on with
  | C a => simp [toPoly]
  | add p q hp hq => simp only [map_add,hp,hq]
  | mul_X p k ih =>
    rw [map_mul,map_mul,ih,map_mul]
    cases k <;> simp [toPoly]

end II159
