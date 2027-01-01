import ArticleOne.I4ContactoAnglePrimitiveProfile
open ArticleI Finset
open scoped Classical
namespace I4Contacto.Angles
noncomputable section

theorem primitiveRepresentative {S : Alphabet} (hs : PrimeSet S) (a : Expn S)
    (pa : 1 < index S a) :
    ∃ (b : Expn S) (g : ℕ), 0 < g ∧ PrimitiveRay b ∧ 1 < index S b ∧ a = g • b := by
  let g := univ.gcd (fun p : S => a p)
  have dv (p : S) : g ∣ a p := gcd_dvd (mem_univ p)
  have nz : g ≠ 0 := by
    intro z
    have eq : a = 0 := by
      ext p
      have h := dv p
      rw [z,zero_dvd_iff] at h
      exact h
    rw [eq] at pa
    simp [index] at pa
  let b : Expn S := Finsupp.equivFunOnFinite.symm (fun p => a p/g)
  have eq : a = g • b := by
    ext p
    have bv : b p = a p/g := by simp [b]
    simp only [Finsupp.nsmul_apply,nsmul_eq_mul,bv]
    exact (Nat.mul_div_cancel' (dv p)).symm
  have prim : PrimitiveRay b := by
    have re : g = g*(univ.gcd (fun p : S => b p)) := by
      calc
        g = univ.gcd (fun p : S => (g • b) p) := by rw [← eq]
        _ = _ := by simp [Finsupp.nsmul_apply,nsmul_eq_mul,Finset.gcd_mul_left]
    unfold PrimitiveRay
    exact (Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero nz)
      (show g*(univ.gcd (fun p : S => b p)) = g*1 by rw [re.symm,mul_one]))
  have pb : 1 < index S b := by
    by_contra! h
    have z : index S b = 1 := by have v := indexPos hs b; omega
    rw [eq,indexNsmul,z,one_pow] at pa
    exact (lt_irrefl _ pa)
  exact ⟨b,g,Nat.pos_of_ne_zero nz,prim,pb,eq⟩

theorem primitiveBasePower {S : Alphabet} (hs : PrimeSet S) (a : Expn S)
    (pa : 1 < index S a) :
    ∃ (b : Expn S) (g : ℕ), 0 < g ∧ PrimitiveRay b ∧ 1 < index S b ∧
      ∀ k : ℕ, index S a ^ k = index S b ^ (g*k) := by
  obtain ⟨b,g,hg,pr,pb,eq⟩ := primitiveRepresentative hs a pa
  refine ⟨b,g,hg,pr,pb,fun k => ?_⟩
  rw [eq,indexNsmul,pow_mul]
