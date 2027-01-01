import Core.Incidence
noncomputable section
namespace II108
open II105 II106 II107 Finset
open scoped Classical
variable {K : Type} [Field K] [CharZero K] {l q : ℕ} [Fact l.Prime]
    {I : Type} {G : I → Type} (t : Data l q I G) {N : I → Set (K × K)}

theorem kidInject {z u : Index q G N} {d : ℕ} (hd : 0 < d)
    (h : kid z d (jet z) = kid u d (jet u)) : z = u := by
  rcases z with ⟨⟨b,g,n,j,r,s⟩,hz⟩
  rcases u with ⟨⟨b',g',n',j',r',s'⟩,hu⟩
  have eb : b = b' := congrArg Sigma.fst h
  subst b'
  simp [kid,jet,lab,Nat.mul_left_inj hd.ne'] at h
  obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := h
  rfl

variable {α : K} {H : ℕ}
abbrev site (z : Good t N α H) : {b : Block N // pivot t N α H b} := ⟨z.val.val.1,z.property⟩

theorem fullRank (act : active t N) (hq : 2 ≤ q) (hl : Nat.Coprime q l)
    (k m n : ℕ) (Z : Fin m ↪ Good t N α H) (U : Fin n ↪ Good t N α H)
    (cover : ∀ i u, (row t N α (H+k) (Z i).val).2 u ≠ 0 → ∃ j, (U j).val = u) :
    (Matrix.of fun i j => (row t N α (H+k) (Z i).val).2 (U j).val).rank = m := by
  let B := {b : Block N // pivot t N α H b}
  have pp (b : B) : ∃ d : ℕ, ∃ w : ℕ → ℝ,
      d ∈ alphabet t b.val.1 ∧
      (∀ a c, 0 < a → 0 < c → w (a*c) = w a + w c) ∧
      (∀ e ∈ alphabet t b.val.1, weight t b.val.1 b.val.2.val e ≠ 0 → e ≠ d → w e < w d) ∧
      ∀ a : ℕ, 0 < a → Nat.Coprime a q →
        (weight t b.val.1 b.val.2.val d).eval (α^(q^(H+k)*a)) ≠ 0 := by
    obtain ⟨d,⟨hd,_,w,add,exp⟩,hv⟩ := b.property k
    exact ⟨d,w,hd,add,exp,hv⟩
  choose D W rule using pp
  let b := fun i => site t (Z i)
  let z := fun i => (Z i).val
  have dp (i) : 0 < D (b i) := by
    have hh := letter t _ hq _ (rule (b i)).1
    exact Nat.pos_of_ne_zero (by intro h; rw [h,mul_zero] at hh;omega)
  have pick (i) : ∃ j, (U j).val.val = kid (z i) (D (b i)) (jet (z i)) ∧
      (row t N α (H+k) (z i)).2 (U j).val ≠ 0 := by
    have cop := dcoprime t _ _ (rule (b i)).1 hl
    let u : Index q G N := ⟨kid (z i) (D (b i)) (jet (z i)),
      Nat.mul_pos (z i).property.1 (dp i),(z i).property.2.mul_left cop⟩
    have nz : (row t N α (H+k) (z i)).2 u ≠ 0 := by
      rw [diagonal t α _ _ _ _ (rule (b i)).1 rfl]
      exact mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.mul_ne_zero (by omega) (dp i).ne')))
        ((rule (b i)).2.2.2 _ (z i).property.1 (z i).property.2)
    obtain ⟨j,hj⟩ := cover i u nz
    exact ⟨j,by rw [hj],by rw [hj];exact nz⟩
  choose J key diag using pick
  let score := fun i => toLex (W (b i) (lab (z i)),(jet (z i)).order)
  refine Eq.trans ?_ (Fintype.card_fin m)
  apply LinearIndependent.rank_matrix
  apply independentOfPivot _ score J diag
  intro i a ne hn
  obtain ⟨e,he,hw,eq,hi,hr,hs⟩ := support t act α (H+k) (z a) (U (J i)).val hn
  have ek := (key i).symm.trans eq
  have same : b i = b a := by have e0 := congrArg Sigma.fst ek; exact Subtype.ext e0
  have labels : lab (z i) * D (b i) = lab (z a) * e :=
    congrArg (fun v : Coord G N => v.2.2.1) ek
  have jets : jet (U (J i)).val = jet (z i) :=
    by have e0 := congrArg (fun v : Coord G N => v.2.2.2) (key i); exact e0
  rw [jets] at hi hr hs ek
  unfold score
  rw [← same]
  by_cases ed : e = D (b i)
  · subst e
    have sameN := Nat.eq_of_mul_eq_mul_right (dp i) labels
    rw [sameN]
    apply Prod.Lex.right
    by_contra! h
    have je : jet (z i) = jet (z a) := by
      unfold Jet.order at h
      exact Prod.ext (by omega) (Prod.ext (by omega) (by omega))
    have hh : kid (z i) (D (b i)) (jet (z i)) = kid (z a) (D (b i)) (jet (z a)) := by
      rw [← je];exact ek
    exact ne (Z.injective (Subtype.ext (kidInject (dp i) hh).symm))
  · apply Prod.Lex.left
    have ep : 0 < e := Nat.pos_of_ne_zero (by intro h; have hh := letter t _ hq _ he;rw [h,mul_zero] at hh;omega)
    have hlt : W (b i) e < W (b i) (D (b i)) := by
      rw [same] at ed ⊢
      exact (rule (b a)).2.2.1 _ he hw ed
    have heq := congrArg (W (b i)) labels
    rw [(rule (b i)).2.1 _ _ (z i).property.1 (dp i),
        (rule (b i)).2.1 _ _ (z a).property.1 ep] at heq
    linarith
