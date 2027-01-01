import ArticleOne.I4ContactoInfinity
open Polynomial
noncomputable section
namespace I4Contacto
variable {K : Type*} [Field K]
lemma regMove {a : K} {ξ : Kˣ} {F : RatFunc K} (h : Reg ((ξ : K)*a) F) :
    Reg a (rot ξ F) := by
  rw [rot,RatFunc.coe_mapRingHom_eq_coe_map,RatFunc.map_apply]
  apply ofDvd (RatFunc.denom_div_dvd _ _)
  change (F.denom.comp _).eval a ≠ 0
  simpa [Reg,eval_comp] using h

lemma rotOne (F : RatFunc K) : rot 1 F = F := by
  rw [rot,RatFunc.coe_mapRingHom_eq_coe_map,RatFunc.map_apply]
  have e (P : K[X]) : shift 1 P = P := by
    change P.comp _ = _
    simp
  rw [e,e,RatFunc.num_div_denom]

lemma regPowers (F : RatFunc K) (ξ : Kˣ) (a : K)
    (h : ∀ j : ℕ, Reg ((ξ : K)^j*a) (rot ξ F - F)) (n : ℕ) :
    Reg a (rot (ξ^n) F - F) := by
  induction n with
  | zero => simp [rotOne,Reg]
  | succ n ih =>
    have t := regMove (a := a) (ξ := ξ^n) (F := rot ξ F - F) (by simpa using h n)
    rw [map_sub,rot_mul,← pow_succ'] at t
    simpa using t.add ih

def average (ξ : Kˣ) (N : ℕ) (F : RatFunc K) :=
  emb (C (N : K)⁻¹) * ∑ j : Fin N, rot (ξ^(j : ℕ)) F

theorem regProjection [CharZero K] (F : RatFunc K) (ξ : Kˣ) (a : K)
    (h : ∀ j : ℕ, Reg ((ξ : K)^j*a) (rot ξ F - F)) {N : ℕ} (hn : 0 < N) :
    Reg a (F - average ξ N F) := by
  have t := regSum (a := a) (fun j : Fin N => rot (ξ^(j : ℕ)) F - F)
    (fun j => regPowers F ξ a h j)
  rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at t
  have inv : emb (C (N : K)⁻¹) * (N : RatFunc K) = 1 := by
    have cast : (N : RatFunc K) = emb (C (N : K)) := by simp
    rw [cast,← map_mul,← map_mul,inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn.ne'),map_one,map_one]
  have r := (regPoly a (C (N : K)⁻¹)).mul t
  rw [mul_sub,← mul_assoc,inv,one_mul] at r
  simpa [average] using (regPoly a (0 : K[X])).sub r

lemma regBack {a : Kˣ} {F : RatFunc K} (h : Reg 1 (rot a F)) :
    Reg (a : K) F := by
  have t := regMove (a := (a : K)) (ξ := a⁻¹) (F := rot a F) (by simpa using h)
  rwa [rot_mul,mul_inv_cancel,rotOne] at t

def orbitPart (G : Subgroup Kˣ) [Fintype G] (a : Kˣ) (P : RatFunc K) :=
  ∑ η : G, rot ((η.val*a)⁻¹) P

lemma orbitFixed (G : Subgroup Kˣ) [Fintype G] (a : Kˣ) (P : RatFunc K) (ξ : G) :
    rot ξ.val (orbitPart G a P) = orbitPart G a P := by
  unfold orbitPart
  rw [map_sum]
  refine Eq.trans ?_ (Equiv.sum_comp (Equiv.mulLeft ξ⁻¹) (fun η : G => rot ((η.val*a)⁻¹) P))
  apply Finset.sum_congr rfl
  intro η _
  rw [rot_mul]
  simp [mul_assoc]

lemma orbitMatches (G : Subgroup Kˣ) [Fintype G] (a : Kˣ) (P F : RatFunc K)
    (only : ∀ b : Kˣ, b ≠ 1 → Reg (b : K) P)
    (base : Reg 1 (rot a F - P)) (ξ : G) (high : Same F (ξ.val*a) a) :
    Reg ((ξ.val*a : Kˣ) : K) (F - orbitPart G a P) := by
  classical
  apply regBack
  rw [map_sub,orbitPart,map_sum,← Finset.add_sum_erase _ _ (Finset.mem_univ ξ)]
  rw [rot_mul,inv_mul_cancel,rotOne,← sub_sub]
  apply Reg.sub
  · unfold Same at high
    simpa using high.add base
  · generalize he : Finset.univ.erase ξ = T
    have hh : ξ ∉ T := by rw [← he]; simp
    clear he
    induction T using Finset.induction_on with
    | empty => simp [Reg]
    | insert η T hη ih =>
      rw [Finset.sum_insert hη,rot_mul]
      apply Reg.add _ (ih (fun h => hh (Finset.mem_insert_of_mem h)))
      apply regRot
      apply only
      intro e
      have u := inv_mul_eq_one.mp e
      have eq : η = ξ := Subtype.ext (mul_right_cancel u)
      exact hh (by rw [eq]; simp)

theorem principal (F : RatFunc K) :
    ∃ P : RatFunc K, (∀ b : Kˣ, b ≠ 1 → Reg (b : K) P) ∧ Reg 1 (F-P) ∧
      Reg 0 P ∧ P.intDegree ≤ 0 := by
  obtain ⟨Q,hq,nd⟩ := F.denom.exists_eq_pow_rootMultiplicity_mul_and_not_dvd
    (RatFunc.denom_ne_zero _) 1
  let D := (X-C (1 : K))^F.denom.rootMultiplicity 1
  have cop : IsCoprime D Q :=
    ((irreducible_X_sub_C 1).coprime_iff_not_dvd.mpr nd).pow_left
  obtain ⟨u,v,bez⟩ := cop
  have dn : D ≠ 0 := pow_ne_zero _ (X_sub_C_ne_zero _)
  have qn : Q ≠ 0 := right_ne_zero_of_mul (hq ▸ RatFunc.denom_ne_zero F : D*Q ≠ 0)
  have ed : emb D ≠ 0 := RatFunc.algebraMap_ne_zero dn
  have eq : emb Q ≠ 0 := RatFunc.algebraMap_ne_zero qn
  let R := F.num*v % D
  let T := F.num*v / D
  have rem : R + D*T = F.num*v := EuclideanDomain.mod_add_div _ _
  refine ⟨emb R / emb D, ?_, ?_, ?_, ?_⟩
  · intro b hb
    apply ofDvd (RatFunc.denom_div_dvd _ _)
    unfold D
    rw [eval_pow,eval_sub,eval_X,eval_C]
    exact pow_ne_zero _ (sub_ne_zero.mpr (fun e => hb (Units.ext e)))
  · have decomp : F - emb R / emb D = emb (F.num*u+T*Q) / emb Q := by
      have f : F = emb F.num / (emb D * emb Q) := by
        rw [← map_mul,← show F.denom = D*Q from hq,RatFunc.num_div_denom]
      have id : F.num - R*Q = (F.num*u+T*Q)*D := by
        linear_combination -F.num * bez - Q * rem
      have i := congrArg emb id
      rw [map_sub,map_mul,map_mul] at i
      conv_lhs => lhs; rw [f]
      field_simp
      linear_combination i
    rw [decomp]
    apply ofDvd (RatFunc.denom_div_dvd _ _)
    exact fun e => nd (dvd_iff_isRoot.mpr e)
  · apply ofDvd (RatFunc.denom_div_dvd _ _)
    unfold D
    rw [eval_pow,eval_sub,eval_X,eval_C]
    exact pow_ne_zero _ (sub_ne_zero.mpr zero_ne_one)
  · by_cases rz : R = 0
    · simp [rz]
    have lt : R.degree < D.degree := Polynomial.degree_mod_lt _ dn
    rw [degree_eq_natDegree rz,degree_eq_natDegree dn,Nat.cast_lt] at lt
    rw [div_eq_mul_inv,RatFunc.intDegree_mul (RatFunc.algebraMap_ne_zero rz) (inv_ne_zero ed),
      RatFunc.intDegree_inv,emb,RatFunc.intDegree_polynomial,RatFunc.intDegree_polynomial]
    omega
