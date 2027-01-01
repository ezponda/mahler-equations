import ArticleOne.I4ContactoActual
open ArticleI Real Finset MvPolynomial
open scoped Classical
namespace I4Contacto
noncomputable section
theorem shortPair {T : Type*} [CommRing T] [IsDomain T] [DecidableEq T]
    {N m a b : ℕ} (R : T) (nz : R ≠ 0) (ψ : (Fin N → ℤ) →+ T)
    (V : (Fin m → Fin (b+1)) → T) (inj : Function.Injective V)
    {A B C : ℝ} (la : A ≤ log (a+1 : ℝ)) (lb : B ≤ log (b+1 : ℝ))
    (big : C < N*A + m*B)
    (small : log ((univ.image (fun z : (Fin N → Fin (a+1)) × (Fin m → Fin (b+1)) =>
      ψ (boxVec N a z.1) - R * V z.2)).card : ℝ) ≤ C) :
    ∃ v : Fin N → ℤ, v ≠ 0 ∧ (∀ i, |v i| ≤ (a : ℤ)) ∧ ∃ y z, ψ v = R*(V y - V z) := by
  let f := fun z : (Fin N → Fin (a+1)) × (Fin m → Fin (b+1)) =>
    ψ (boxVec N a z.1) - R * V z.2
  have coll : ¬ Function.Injective f := by
    intro hi
    change log ((univ.image f).card : ℝ) ≤ C at small
    rw [card_image_of_injective _ hi,card_univ,Fintype.card_prod,Fintype.card_fun,
      Fintype.card_fun] at small
    simp only [Fintype.card_fin,Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_one] at small
    rw [log_mul (by positivity) (by positivity),log_pow,log_pow] at small
    exact big.not_ge ((add_le_add (mul_le_mul_of_nonneg_left la (Nat.cast_nonneg N))
      (mul_le_mul_of_nonneg_left lb (Nat.cast_nonneg m))).trans small)
  unfold Function.Injective at coll
  push Not at coll
  obtain ⟨⟨x,y⟩,⟨u,v⟩,eq,ne⟩ := coll
  change ψ (boxVec N a x) - R*V y = ψ (boxVec N a u) - R*V v at eq
  refine ⟨boxVec N a x - boxVec N a u,?_,?_,y,v,?_⟩
  · intro h
    have e := sub_eq_zero.mp h
    rw [e] at eq
    have ey := inj (mul_left_cancel₀ nz (sub_right_injective eq))
    have ex : x = u := by
      funext i
      apply Fin.ext
      exact_mod_cast (show ((x i).val : ℤ) = (u i).val from congrFun e i)
    exact ne (by rw [ex,ey])
  · intro i
    change |((x i).val : ℤ) - (u i).val| ≤ (a : ℤ)
    exact abs_le.mpr (by omega)
  · rw [map_sub,mul_sub]
    linear_combination eq
theorem budgetGap {H G ρ e C h ε c D F N : ℝ}
    (ph : 0 < H) (pr : 0 ≤ ρ) (pd : 0 < D)
    (margin : e*(C+2)*(1-F/D)+e*ε+e*h/H < ρ*c)
    (dense : c*H*D ≤ G*N) :
    e*D*((C+2)*H+h+ε*H) < N*(ρ*G)+e*F*((C+2)*H) := by
  have a := mul_lt_mul_of_pos_right margin (mul_pos ph pd)
  have hd := mul_le_mul_of_nonneg_left dense pr
  field_simp at a
  nlinarith

variable {I : Type} {E : List ℤ} {N d : ℕ}
structure Cells (I : Type) (E : List ℤ) (N d : ℕ) where
  ν : Fin N → I →₀ ℕ
  j : Fin N → ℕ
  deg : ∀ i, (ν i).degree ≤ d
  mem : ∀ i, (j i : ℤ) ∈ E
  inj : Function.Injective (fun i => (ν i, j i))

def Cells.poly (s : Cells I E N d) (v : Fin N → ℤ) :=
  ∑ i, candidateTerm (s.ν i) (s.j i) (v i)

lemma Cells.offer (s : Cells I E N d) (v : Fin N → ℤ) {L : ℕ}
    (size : ∀ i, (v i).natAbs ≤ 2^L) : Offer E L N d (s.poly v) :=
  ⟨N,(Nat.lt_two_pow_self (n:=N)).le,_,fun i => smallCell _ _ _ (s.mem i) (size i) (s.deg i),rfl⟩

lemma Cells.nonzero (s : Cells I E N d) (v : Fin N → ℤ) (nz : v ≠ 0) : s.poly v ≠ 0 := by
  let a := fun i => Finsupp.mapDomain some (s.ν i) + Finsupp.single none (s.j i)
  have inj : Function.Injective a := by
    intro i j e
    apply s.inj
    apply Prod.ext
    · ext b
      have h := DFunLike.congr_fun e (some b)
      simpa [a,Finsupp.mapDomain_apply_of_injective (show Function.Injective (@some I) from fun _ _ h => Option.some.inj h)] using h
    · have h := DFunLike.congr_fun e none
      simpa [a,Finsupp.mapDomain_apply, Finsupp.sum] using h
  intro z
  apply nz
  funext i
  have h := congrArg (fun P : Form I => P.coeff (a i)) z
  simp only [Cells.poly,coeff_sum,candidateTerm,rename_monomial,X_pow_eq_monomial,
    monomial_mul_monomial,mul_one,coeff_monomial] at h
  change (∑ j, if a j = a i then (v j:K) else 0) = 0 at h
  simpa [inj.eq_iff] using h
