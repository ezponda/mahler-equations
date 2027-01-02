import MahlerEquations.ArticleI.ExternalInputs
import ArticleOne.I4DescensoOriginal
import ArticleOne.I4DescensoTx
namespace I4Descenso
open ArticleI Plan PowerSeries Finset Filter
noncomputable section

theorem polynomialWindow [ExternalInput.Evertse] {budget R : ℕ} (S : Alphabet) (hs : PrimeSet S) (B D N : ℕ)
    (ρ C₀ : ℝ) (hp : 0 < ρ) (hc : 1 ≤ C₀) (tiny : (2*(D:ℝ)+5)*ρ < 1/2)
    (cat : Catalogue S budget R) :
    ∀ᶠ Q : ℕ in atTop, ∀ {u w cut : ℕ} {I J : Type} (A : Finset J)
      (p : J → Plan N B D) (v : J → Fin N → I) (c : J → ℚ)
      (jp jm : PS) (plus Y : I → PS) (P : MP I),
      P = ∑ j ∈ A, c j • word (p j).seeds (v j) →
      (∀ j ∈ A, Geometry (p j) cat Q u w cut ρ C₀) →
      (∀ j ∈ A, (p j).J cat Q true = jp ∧ (p j).J cat Q false = jm) →
      (∀ j ∈ A, ∀ k ∈ (p j).seeds, (p j).series S k = Y (v j k) ∧
        Low (u*Q) ((p j).part S Q (u*Q+w) true k) (plus (v j k))) →
      Copies (u*Q) w ((jp*jm)*MvPolynomial.aeval Y P)
        (PowerSeries.C (coeff 0 jm) * MvPolynomial.aeval Y (Tx (u*Q) jp plus P)) := by
  filter_upwards [combined S hs B D N ρ C₀ hp hc tiny cat] with Q step
  intro u w cut I J A p v c jp jm plus Y P rep geo filters inputs
  rw [rep,txSum,map_sum,map_sum,mul_sum,mul_sum]
  apply Copies.sum
  intro j hj
  rw [map_smul,map_smul,mul_smul_comm,mul_smul_comm,txWord]
  apply Copies.smul
  have h := step (p j) (geo j hj)
  rw [(filters j hj).1,(filters j hj).2] at h
  have e : ∏ k ∈ (p j).seeds, (p j).series S k =
      MvPolynomial.aeval Y (word (p j).seeds (v j)) := by
    rw [word,map_prod]
    exact prod_congr rfl fun k hk => by rw [MvPolynomial.aeval_X,(inputs j hj k hk).1]
  rw [e] at h
  convert h using 1
  congr 1
  unfold translate
  refine sum_congr rfl fun t ht => ?_
  have eq := Low.mul (show Low (u*Q) jp jp from fun _ _ => rfl)
    (Low.prod t _ _ fun k hk => (inputs j hj k (mem_powerset.mp ht hk)).2)
  rw [eq _ le_rfl]
  exact congrArg (_ • ·) (prod_congr rfl fun k hk => (inputs j hj k (mem_sdiff.mp hk).1).1.symm)

end
end I4Descenso
