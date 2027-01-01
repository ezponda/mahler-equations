import ArticleOne.I4ContactoSections
open ArticleI Polynomial
namespace I4Contacto
noncomputable section
variable {ι : Type*} [Fintype ι] {p n m d l c : ℕ}

theorem zeroSection (hp : p.Prime) (loss : l+c < m)
    (x : ι → Term p) (e : ∀ i, (x i).g = 1)
    (conduct : ∀ i, (x i).a.level.factorization p ≤ c) (E : K[X]) (e0 : E.coeff 0 = 0)
    (small : ∀ ξ : Kˣ, ξ^(p^n) = 1 → let F := emb E + ∑ i, (x i).rat
                                     (rot ξ F-F).denom.natDegree < p^l ∧
                                     (rot ξ F-F).num.natDegree < p^l)
    (high : p^m ∣ d) (low : ¬ p^n ∣ d) (a : Option Label) :
    (E : Series) + ∑ i, (x i).ps ∈ avoids d a := by
  let : NeZero (p^n) := ⟨pow_ne_zero _ hp.ne_zero⟩
  let G := rootsOfUnity (p^n) K
  let : Fintype G := Fintype.ofFinite (rootsOfUnity (p^n) K)
  let F := ∑ i, (x i).rat
  let S := ∑ i, (x i).ps
  obtain ⟨g,prim⟩ := primitiveLevel hp n
  have pow : g.val^(p^n) = 1 := by
    apply Units.ext
    rw [Units.val_pow_eq_pow_val]
    exact prim.pow_eq_one
  have en : E.coeff d = 0 := by
    have nd : d ≠ 0 := fun z => low (z ▸ dvd_zero _)
    have lt : p^l < d := lt_of_lt_of_le (pow_lt_pow_right₀ hp.one_lt (show l < m by omega))
      (Nat.le_of_dvd (Nat.pos_of_ne_zero nd) high)
    apply zeroInfinity x E g.val (le_refl _) ((small _ pow).2.trans lt)
    intro t
    have r := orderOf_dvd_iff_pow_eq_one.mp t
    apply low
    apply (prim.pow_eq_one_iff_dvd d).mp
    have b := congrArg Units.val r
    rw [Units.val_pow_eq_pow_val] at b
    exact b
  apply (avoids d a).add_mem (polyAvoid E e0 a (.inl en))
  obtain ⟨U,inv,reg,z,b,clean⟩ := zeroRows hp loss G x e conduct E
    (fun ξ => (small ξ.val ((mem_rootsOfUnity _ _).mp ξ.property)).1)
  have fr : Reg 0 F := regSum _ fun i => (x i).reg
  have rep : Represents F S := sumRep _ _ fun i => (x i).rep
  have sz : PowerSeries.constantCoeff S = 0 := by simp [S,map_sum,Term.zero]
  have bd : (F-U).intDegree ≤ 0 := by
    rw [sub_eq_add_neg]
    apply addDegree (D := 0) (degreeSum _ _ fun i => (x i).bound)
    rwa [RatFunc.intDegree_neg]
  obtain ⟨T,mem,t⟩ := excludedSeries _ (fr.sub reg) (regSubZero fr reg (evalZero rep sz) z)
    bd (p^m) (by
      intro y hy
      have u := (clean y hy).sub (regPoly _ E)
      rw [add_sub_assoc,add_sub_cancel_left] at u
      exact u)
  have sr : Represents U (S-T) := by simpa using rep.sub t
  have fixed : rotate g (S-T) = S-T := by
    have r := sr.rotate g
    rw [inv ⟨g.val,(mem_rootsOfUnity _ _).mpr pow⟩] at r
    exact r.seriesEq sr
  have sm : S ∈ seedSpace := by
    apply Submodule.sum_mem
    intro i _
    rw [Term.ps,e i,rotateOne]
    exact seedSpace.smul_mem _ (dilateMem (x i).pos (seedMem _))
  have stay := fixedAvoid hp low a (seedSpace.sub_mem sm (toSeed mem)) prim fixed
  simpa [S] using (avoids d a).add_mem stay (cleanAvoid high a mem)

theorem zeroTest (hp : p.Prime) (loss : l+c < m)
    (x : ι → Term p) (e : ∀ i, (x i).g = 1)
    (conduct : ∀ i, (x i).a.level.factorization p ≤ c) (E : K[X]) (e0 : E.coeff 0 = 0)
    (high : p^m ∣ d) (low : ¬ p^n ∣ d) (a : Option Label) {v : K} (hv : v ≠ 0)
    (detected : (E : Series) + (∑ i, (x i).ps) - v • V d (basisSeed a) ∈ avoids d a) :
    ∃ ξ : Kˣ, ξ^(p^n) = 1 ∧
      let F := emb E + ∑ i, (x i).rat
      p^l ≤ max (rot ξ F-F).denom.natDegree (rot ξ F-F).num.natDegree := by
  by_contra! h
  apply forbidden (d := d) a (Nat.pos_of_ne_zero (fun z => low (z ▸ dvd_zero _))) hv detected
  apply zeroSection hp loss x e conduct E e0 _ high low
  intro ξ ht
  exact max_lt_iff.mp (lt_of_not_ge (h ξ ht))
