import ArticleOne.I4ContactoEdge
open ArticleI PowerSeries
namespace I4Contacto
noncomputable section
variable {p n h : ℕ} {u v : Series} {g : Rot p}
lemma smallRot (g : Rot p) (a : shortZ h u) : shortZ h (rotate g u) := by
  apply finiteShort
  intro i hi
  change coeff i (rescale (rootVal p g) u) = _
  rw [coeff_rescale,shortVanish a hi,mul_zero]

lemma smallSub (a : shortZ h u) (b : shortZ h v) : shortZ h (u-v) := by
  apply finiteShort
  intro i hi
  rw [map_sub,shortVanish a hi,shortVanish b hi,sub_zero]

-- Finite-order variant of Exact.FixedConstants.fixedRatio.
lemma shortRatio (prim : IsPrimitiveRoot (rootVal p g) (p^n)) (width : h < p^n)
    (a : shortZ h u) (b : shortZ h v) (nz : u ≠ 0)
    (inv : u * rotate g v = v * rotate g u) : ∃ c : K, v = c • u := by
  classical
  have pick (s : Series) (ne : s ≠ 0) : ∃ i, coeff i s ≠ 0 := by
    by_contra! h
    exact ne ((forall_coeff_eq_zero s).mp h)
  let i := Nat.find (pick u nz)
  let c := coeff i v / coeff i u
  refine ⟨c,?_⟩
  let w := v - c • u
  have ni : coeff i u ≠ 0 := Nat.find_spec (pick u nz)
  have z : coeff i w = 0 := by simp [w,c,div_mul_cancel₀ _ ni]
  have e : u * rotate g w = w * rotate g u := by
    unfold w
    rw [map_sub,map_smul,mul_sub,sub_mul,mul_smul_comm,smul_mul_assoc,inv]
  by_contra ne
  have t := pick w (sub_ne_zero.mpr ne)
  let j := Nat.find t
  have nj : coeff j w ≠ 0 := Nat.find_spec t
  have li : i < p^n := lt_of_le_of_lt (le_of_not_gt fun q => ni (shortVanish a q)) width
  have lj : j < p^n := by
    by_contra! r
    apply nj
    simp [w,shortVanish a (width.trans_le r),shortVanish b (width.trans_le r)]
  have l (k) (hk : k < i) : coeff k u = 0 := not_not.mp (Nat.find_min (pick u nz) hk)
  have r (k) (hk : k < j) : coeff k w = 0 := not_not.mp (Nat.find_min t hk)
  have E := congrArg (coeff (i+j)) e
  rw [firstProduct l (initialRotation g r),add_comm i j,firstProduct r (initialRotation g l)] at E
  change coeff i u * coeff j (rescale _ _) = coeff j w * coeff i (rescale _ _) at E
  rw [coeff_rescale,coeff_rescale] at E
  have ij : i = j := by
    apply prim.pow_inj li lj
    apply mul_left_cancel₀ (mul_ne_zero ni nj)
    linear_combination -E
  exact nj (ij ▸ z)

lemma reducedBound {R : RatFunc K} {f : Series} (rep : Represents R f)
    (nz : u ≠ 0) (a : shortZ h u) (b : shortZ h (u*f)) :
    max R.denom.natDegree R.num.natDegree ≤ h := by
  obtain ⟨Q,d,rfl⟩ := a
  obtain ⟨P,e,t⟩ := b
  have q : Q ≠ 0 := fun z => nz (by simp [z])
  have eq := rep.unique (show Represents (emb P / emb Q) f from ⟨P,Q,q,rfl,t⟩)
  rw [eq]
  apply max_le ((Polynomial.natDegree_le_of_dvd (RatFunc.denom_div_dvd _ _) q).trans d)
  by_cases z : P = 0
  · simp [z]
  exact (Polynomial.natDegree_le_of_dvd (RatFunc.num_div_dvd _ q) z).trans e

theorem noInvariantRow {S : Alphabet} {ι : Type} [Fintype ι]
    (hs : PrimeSet S) (x : S) (f : ι → Series)
    (sol : ∀ i, SolutionOn S (f i)) (fix : ∀ i, f i ∈ fixedMod x.val)
    (li : LinearIndependent K (cl ∘ f)) :
    ∃ J : ℕ, ∀ n ≥ J, ∀ h : ℕ, h+h < x.val^(n-J) →
      ∀ (a b : Series) (A : ι → Series), a ≠ 0 → shortZ h a → shortZ h b →
      (∀ i, shortZ h (A i)) →
      (∀ g : Rot x.val, g^(x.val^n) = 1 →
        (∀ i, a * rotate g (A i) = A i * rotate g a) ∧
        (∑ i, A i * rotate g a * increment (f i) g) = b * rotate g a - a * rotate g b) →
      ∀ i, A i = 0 := by
  obtain ⟨J,t⟩ := uniformIncrement hs x f sol fix li
  refine ⟨J,?_⟩
  intro n hn h width a b A nz da db dA inv
  have hp := hs x.val x.property
  obtain ⟨g,prim⟩ := primitiveLevel hp n
  have pow : g^(x.val^n) = 1 := by
    apply Subtype.ext
    apply Units.ext
    change ((g.val^(x.val^n) : Kˣ) : K) = 1
    rw [Units.val_pow_eq_pow_val]
    exact prim.pow_eq_one
  have le : h < x.val^n := (Nat.le_add_right h h).trans_lt
    (width.trans_le (Nat.pow_le_pow_right hp.pos (Nat.sub_le _ _)))
  choose w eq using fun i => shortRatio prim le da (dA i) nz ((inv g pow).1 i)
  intro i
  by_contra v
  obtain ⟨ξ,R,e,rep,deg⟩ := t n hn w ⟨i,fun u => v (by rw [eq,u,zero_smul])⟩
  have y : rotate ξ a ≠ 0 := by
    intro z
    apply nz
    simpa [← rotateMul,rotateOne] using congrArg (rotate ξ⁻¹) z
  have id : (a*rotate ξ a)*increment (∑ j, w j • f j) ξ =
      b*rotate ξ a - a*rotate ξ b := by
    rw [← (inv ξ e).2,increment,map_sum,← Finset.sum_sub_distrib,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [map_smul,← smul_sub,eq j,smul_mul_assoc,smul_mul_assoc,mul_smul_comm,increment]
  apply width.not_ge
  refine deg.trans (reducedBound rep (mul_ne_zero nz y) (shortMul da (smallRot ξ da)) ?_)
  rw [id]
  exact smallSub (shortMul db (smallRot ξ da)) (shortMul da (smallRot ξ db))
