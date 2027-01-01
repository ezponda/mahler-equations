import Core.Pole218
noncomputable section
namespace II218
open II106 II174 II175 II176 II177 Polynomial
abbrev Input26 := {i : ℕ // 0 < i ∧ ¬ 20 ∣ i}
def data26 : Data 5 4 Unit (fun _ => Input26) where
  A _ := liftInt (X-2)
  B _ := liftInt 1
  D _ := liftInt 1
  more _ := ∅
  P _ _ := 0
  p _ i := liftInt (X^i.val*(1-X))
  a _ _ := 1
  b _ _ := 1
  ok _ := by
    refine ⟨integral _ _,integral _ _,integral _ _,by simp,fun i => ⟨integral _ _,?_,one_pos,one_pos⟩⟩
    simp [liftInt,zero_pow i.property.1.ne']
local instance primeFive218 : Fact (Nat.Prime 5) := ⟨by decide⟩
variable (k : Type) [Field k] [CharP k 5] [IsAlgClosed k]
theorem first [Algebra (ZMod 5) k] [Algebra.IsAlgebraic (ZMod 5) k] : R1 k data26 := by
  have cop : Nat.Coprime 4 5 := by decide
  have hq : 2 ≤ 4 := by decide
  have tor (x : kˣ) : 0 < orderOf x := orderOf_pos_iff.mpr (finite_powers.mp (finiteOrbit (l := 5) x))
  have ok : GlobalTest 5 4 (fun i => canon 4 (divisor data26 k i)) := by
    rw [compareIff 5 4 tor]
    refine ⟨fun i e => ?_,fun i j h => (h (Subsingleton.elim _ _)).elim⟩
    obtain ⟨u,hu⟩ := (canon_one hq cop (divisor data26 k i) (m := 1) (by simp [valid])).mpr e
    have nz : (2:k) ≠ 0 := by
      have h := ZMod.castHom (dvd_refl 5) k
      exact fun he => (by decide : (2:ZMod 5) ≠ 0) (h.injective (by simpa [map_ofNat] using he))
    let x := Units.mk0 2 nz
    have A : red k (data26.A i) = X-C (2:k) := by simp [data26,reduce,map_ofNat]
    simp only [divisor,ordRF,A,pow_one] at hu
    have v (z : kˣ) : u z = 0 := by
      by_contra hn
      apply empty (by decide : 3 ≤ 4) cop x u.support _ z (Finsupp.mem_support_iff.mpr hn)
      intro y hy ne
      have e := hu y
      rw [rootMultiplicity_eq_zero (by
        simp only [IsRoot,eval_sub,eval_X,eval_C,sub_eq_zero]
        exact fun h => ne (Units.ext h)),Nat.cast_zero] at e
      rw [Finsupp.mem_support_iff,← sub_eq_zero.mp e.symm]
      exact Finsupp.mem_support_iff.mp hy
    have b := hu x
    rw [v,v,sub_self] at b
    change ((rootMultiplicity (2:k) (X-C (2:k)) : ℕ) : ℚ) = 0 at b
    rw [rootMultiplicity_X_sub_C_self] at b
    norm_num at b
  constructor
  · intro i m hm e
    apply ok.1 i
    exact (canon_one hq cop _ hm).mp (by simpa only [divisor_apply] using e)
  intro i m j n hm hn ne r p e
  apply ok.2 i m j n hm hn ne r p
  apply (canon_pair hq cop _ _ hm hn r).mp
  simpa only [divisor_apply] using e
theorem second :
    (¬ ∃ u v : RatFunc k, sig 4 u - u = rf 1/rf (X-2) ∧
      sig 4 v - (rf (X-2))^(5-1)*v = rf 1/rf (X-2)*(u-(sig 4 u)^5)) ∧
    (∀ n : Fin 5, ¬ ∃ f : RatFunc k, (4 : RatFunc k) * sig 4 f - f =
      rf (X * derivative (X-2)) / rf (X-2) + (n.val : RatFunc k)) := by
  let h := ZMod.castHom (dvd_refl 5) k
  have nz : (2:k) ≠ 0 := fun he => (by decide : (2:ZMod 5) ≠ 0) (h.injective (by simpa [map_ofNat] using he))
  have qn : ((4:ℕ):k) ≠ 0 := by rw [Ne,CharP.cast_eq_zero_iff k 5];decide
  let x := Units.mk0 2 nz
  have an : (X-2:k[X]) ≠ 0 := by
    intro e
    have := congrArg (eval (0:k)) e
    simp [nz] at this
  have uni (y : kˣ) (hy : y ≠ x) : ¬ (X-2:k[X]).IsRoot (y:k) := by
    simp only [IsRoot,eval_sub,eval_X,eval_ofNat,sub_eq_zero]
    exact fun h => hy (Units.ext h)
  have m : (X-2:k[X]).rootMultiplicity (x:k) = 1 := by
    change (X-2:k[X]).rootMultiplicity 2 = 1
    rw [show (2:k[X]) = C 2 by rw [show (2:k) = 1+1 by norm_num, map_add,map_one]; norm_num,rootMultiplicity_X_sub_C_self]
  constructor
  · rintro ⟨u,v,e,_⟩
    exact noSolve (by decide : 3 ≤ 4) (by decide : Nat.Coprime 4 5) qn _ 1 an one_ne_zero x uni
      (by simp [m]) 1 0 (by simp) u (by simpa using e)
  · rintro n ⟨f,e⟩
    exact noSolve (by decide : 3 ≤ 4) (by decide : Nat.Coprime 4 5) qn _ X an X_ne_zero x uni
      (by rw [rootMultiplicity_eq_zero (by simp [IsRoot]),m];decide) 4 n.val qn f (by simpa using e)
open II172 Finset
theorem sparse {K : Type} [Field K] [IsAlgClosed K] {p q : ℕ} {A B : K[X]}
    (hb : B ≠ 0) (hq : 0 < q) (hp : 1 < p)
    (ha : A.natDegree < B.natDegree + q*(p-1))
    (small : ∀ x : K, x ≠ 0 → B.rootMultiplicity x < p-1)
    (s : Finset Input26) (miss : ∀ i ∈ s, ∀ j : ℕ, i.val ≠ B.natDegree + q*p*j)
    (c : Input26 → K) (j : Input26) (hj : j ∈ s) (ne : c j ≠ 0)
    (f : RatFunc K) (h0 : f.denom.eval 0 ≠ 0) (hf : f.num.eval 0 = 0)
    (e : f - rf A*sig q f - rf B*(sig q f)^p = ∑ i ∈ s, rf (C (c i)*X^i.val)) : False := by
  let g := ∑ i ∈ s, C (c i)*X^i.val
  have R : f - rf A*sig q f - rf B*(sig q f)^p = rf g := by
    simpa only [g,rf,map_sum] using e
  have H := polynomial hq hp hb small f h0 R
  let F := f.num
  have E : op p q A B F = g := by
    have r : rf F - rf A*sig q (rf F) - rf B*(sig q (rf F))^p = rf g :=
      congrArg (fun z => z - rf A*sig q z - rf B*(sig q z)^p) H.symm |>.trans R
    apply (IsFractionRing.injective K[X] (RatFunc K))
    simpa [rf,sig,op] using r
  have nz : F ≠ 0 := by
    intro z
    have h := congrArg (fun P : K[X] => P.coeff j.val) E
    simp only [op,z,zero_comp,mul_zero,zero_pow (by omega : p ≠ 0),sub_zero,
      coeff_zero,g,finsetSum_coeff,coeff_C_mul_X_pow,Subtype.val_inj] at h
    exact ne (by simpa [hj] using h.symm)
  have pos : 0 < F.natDegree := by
    by_contra! h
    apply nz
    rw [eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero h),coeff_zero_eq_eval_zero,
      show F.eval 0 = 0 from hf,map_zero]
  let n := B.natDegree + q*p*F.natDegree
  have deg : g.natDegree = n := by rw [← E];exact degOp hb hq hp ha pos
  have gn : g ≠ 0 := ne_zero_of_natDegree_gt (by rw [deg];exact (Nat.add_pos_right _ (Nat.mul_pos (Nat.mul_pos hq (by omega : 0 < p)) pos) : 0 < n))
  apply leadingCoeff_ne_zero.mpr gn
  rw [← coeff_natDegree,deg]
  unfold g
  rw [finsetSum_coeff]
  apply sum_eq_zero
  intro i hi
  rw [coeff_C_mul_X_pow]
  apply ite_eq_right
  intro eq
  exact miss i hi F.natDegree eq.symm
theorem tests26 [Algebra (ZMod 5) k] [Algebra.IsAlgebraic (ZMod 5) k] : tests k data26 := by
  obtain ⟨a,b⟩ := first k
  have A (i) : red k (data26.A i) = X-2 := by simp [data26,reduce]
  have B (i) : red k (data26.B i) = 1 := by simp [data26,reduce]
  have D (i) : red k (data26.D i) = 1 := by simp [data26,reduce]
  refine ⟨fun i => ?_,a,b,fun i => ?_⟩
  · rw [A,B,D,mul_one,mul_one]
    intro h
    have := congrArg (fun p : k[X] => p.coeff 1) h
    norm_num [coeff_X] at this
  simp only [A,B,D]
  refine ⟨(second k).1,(second k).2,?_⟩
  rintro s c ⟨j,hj,hc⟩ ⟨f,h0,hf,e⟩
  apply sparse (p := 5) (q := 4) (A := X-2) (B := 1) one_ne_zero (by decide)
    (by decide) _ _ s _ c j hj hc f h0 hf
  · rw [e]
    apply Finset.sum_congr rfl
    intro i _
    have n : rf (1-X : k[X]) ≠ 0 := by
      apply (map_ne_zero_iff _ (IsFractionRing.injective k[X] (RatFunc k))).mpr
      intro h
      have := congrArg (eval (0:k)) h
      simp at this
    simp [data26,reduce,← mul_assoc]
    rw [show rf (C (c i)*X^i.val*(1-X)) = rf (C (c i)*X^i.val)*rf (1-X) by simp [rf],
      mul_div_cancel_right₀ _ n]
  · have h := natDegree_sub_le (X:k[X]) 2
    norm_num at h
    norm_num
    omega
  · intro x _
    rw [rootMultiplicity_eq_zero (by simp [IsRoot])]; decide
  · intro i _ j e
    apply i.property.2
    exact ⟨j,by simpa using e⟩
end II218
