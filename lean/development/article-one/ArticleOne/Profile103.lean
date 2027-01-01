import ArticleOne.I4ContactoAnglePrimitiveProfile
open ArticleI I4Contacto I4Contacto.Angles Real Finset
open scoped Classical
namespace Profile103
variable {S : Alphabet}

theorem unique (hs : PrimeSet S) {a b : Expn S}
    (pa : 1 < index S a) (pb : 1 < index S b)
    (pra : PrimitiveRay a) (prb : PrimitiveRay b) (p : S)
    (pos : 0 < Effective.direction a p)
    (eq : Effective.direction a p = Effective.direction b p) : a = b := by
  let A := log (index S a)
  let B := log (index S b)
  have pA : 0 < A := log_pos (by exact_mod_cast pa)
  have pB : 0 < B := log_pos (by exact_mod_cast pb)
  have pp : 0 < log (p.val:ℝ) := log_pos (by exact_mod_cast (hs _ p.property).one_lt)
  change 0 < (a p:ℝ)*log p.val/A at pos
  have ap : a p ≠ 0 := by
    intro z
    simp [z] at pos
  change (a p:ℝ)*log p.val/A = (b p:ℝ)*log p.val/B at eq
  have cross : (a p:ℝ)*B = (b p:ℝ)*A := by
    apply mul_right_cancel₀ pp.ne'
    linear_combination (div_eq_div_iff pA.ne' pB.ne').mp eq
  have e : a p • b = b p • a := by
    apply indexInj hs
    rw [indexNsmul,indexNsmul]
    have eqR : (index S b:ℝ)^(a p) = (index S a:ℝ)^(b p) := by
      apply Real.log_injOn_pos (pow_pos (Nat.cast_pos.mpr (indexPos hs b) : (0:ℝ) < _) _)
        (pow_pos (Nat.cast_pos.mpr (indexPos hs a) : (0:ℝ) < _) _)
      rw [log_pow,log_pow]
      exact cross
    exact_mod_cast eqR
  have h : (univ.gcd fun q : S => a p*b q) = (univ.gcd fun q : S => b p*a q) := by
    congr 1
    funext q
    simpa [Finsupp.smul_apply] using congrArg (fun x : Expn S => x q) e
  rw [Finset.gcd_mul_left, Finset.gcd_mul_left, pra, prb,mul_one,mul_one] at h
  have hp : a p = b p := by simpa using h
  rw [← hp] at e
  ext q
  apply Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero ap)
  simpa [Finsupp.smul_apply] using congrArg (fun x : Expn S => x q) e.symm

theorem gap {ι : Type} [Fintype ι] (hs : PrimeSet S) (base : ι → Expn S)
    (distinct : Function.Injective base) (pos : ∀ i, 1 < index S (base i))
    (prim : ∀ i, PrimitiveRay (base i)) :
    ∃ Δ > 0, ∀ i j : Option ι, ∀ p : S, i ≠ j → 0 < rayProfile base i p →
      Δ ≤ |rayProfile base i p - rayProfile base j p| := by
  let f := rayProfile base
  have neq (i j : Option ι) (p : S) (ne : i ≠ j) (h : 0 < f i p) : f i p ≠ f j p := by
    intro same
    cases i with
    | none => exact (lt_irrefl (0:ℝ)) h
    | some i =>
      cases j with
      | none => exact h.ne' same
      | some j => exact ne (congrArg some (distinct
          (unique hs (pos i) (pos j) (prim i) (prim j) p h same)))
  let T := insert (1:ℝ) (univ.image (fun z : Option ι × Option ι × S =>
    if f z.1 z.2.2 = f z.2.1 z.2.2 then 1 else |f z.1 z.2.2 - f z.2.1 z.2.2|))
  have ht : T.Nonempty := ⟨1,mem_insert_self ..⟩
  refine ⟨T.min' ht,?_,?_⟩
  · have all (x) (hx : x ∈ T) : 0 < x := by
      rcases mem_insert.mp hx with rfl|hx
      · exact one_pos
      obtain ⟨z,_,rfl⟩ := mem_image.mp hx
      split
      · exact one_pos
      · exact abs_pos.mpr (sub_ne_zero.mpr (by assumption))
    exact all _ (min'_mem _ _)
  · intro i j p ne h
    apply min'_le
    apply mem_insert_of_mem
    exact mem_image.mpr ⟨(i,j,p),mem_univ _,ite_eq_right (neq i j p ne h)⟩

end Profile103
