import Core.Joint239
noncomputable section
namespace II240
open II106 II150 II151 II153 II154 II157 II161 II232 II236 II237 MvPolynomial
open scoped Classical
variable {K L : Type} [Field K] [CharZero K] [NormedField L]
    {l q m M J : ℕ} [hp : Fact l.Prime] [NormedAlgebra ℚ_[l] L]
    {j : K →+* L} {I : Type} {G : I → Type} {N : I → Set (K × K)}
    {t : Data l q I G} {u : Fin m → Index q G N} {T : Tags N G} {d : Pair l j T J}
variable (g : Grid t j u M J) (a : Model t d) (gp : g.par = a.par)
    {C Ω A S : Type} [Field C] [Algebra (ZMod l) C] [Field Ω] [Field A]
    (w : World C Ω A)
theorem select (s : Columns l j G) (ai : Function.Injective (eval₂Hom w.inc (point s w)))
    (f : S → Fin s.count) (inj : Function.Injective f) (n : S → ℕ)
    (len : ∀ i, n i ≤ s.len (f i)) :
    Function.Injective (eval₂Hom w.inc (read n (fun i => F j w (argument s (f i))))) := by
  let := w.inc.toAlgebra
  let h : Ix n → (Σ i, Fin (s.len i)) := fun i => ⟨f i.1,Fin.castLE (len i.1) i.2⟩
  have hi : Function.Injective h := by
    rintro ⟨i,x⟩ ⟨k,y⟩ eq
    have e : i = k := inj (congrArg Sigma.fst eq)
    subst k
    have v : x.val = y.val := congrArg (fun z => z.2.val) eq
    rw [Fin.ext v]
  have gen : AlgebraicIndependent Ω (point s w) := ai
  have sub := gen.comp (s.index.symm ∘ h) (s.index.symm.injective.comp hi)
  have E : point s w ∘ (s.index.symm ∘ h) = read n (fun i => F j w (argument s (f i))) := by
    funext z
    simp only [point,Function.comp_apply,reduced,lifted]
    rw [Equiv.apply_symm_apply]
    rfl
  rw [E] at sub
  exact sub
include gp in
theorem extract (ai : Function.Injective (eval₂Hom w.inc (point g.columns w)))
    (r : S → Fin g.columns.count)
    (inj : Function.Injective (fun i => (g.columns.block (r i),g.columns.site (r i),g.columns.order (r i))))
    (n : S → ℕ) (len : ∀ i, n i ≤ g.columns.len (r i)) :
    Function.Injective (eval₂Hom w.inc (read (fun z : S × Rect d.P d.Q => n z.1)
      (fun z => F j w (obs _ (g.columns.pos (r z.1)) (g.columns.order (r z.1))
        (II159.raw a (g.columns.block (r z.1)) z.2))))) := by
  let f : S × Rect d.P d.Q → Fin g.columns.count := fun z => sibling g a gp (r z.1) z.2
  have eq (z : S × Rect d.P d.Q) := sib_fields g a gp (r z.1) z.2
  have fi : Function.Injective f := by
    rintro ⟨i,x⟩ ⟨k,y⟩ E
    change sibling g a gp (r i) x = sibling g a gp (r k) y at E
    obtain ⟨b,s,o,_,p⟩ := sib_fields g a gp (r i) x
    obtain ⟨b',s',o',_,p'⟩ := sib_fields g a gp (r k) y
    rw [E] at b s o p
    exact Prod.ext (inj (Prod.ext (b.symm.trans b') (Prod.ext (s.symm.trans s') (o.symm.trans o'))))
      (p.symm.trans p')
  have E (z : S × Rect d.P d.Q) : argument g.columns (f z) =
      obs _ (g.columns.pos (r z.1)) (g.columns.order (r z.1))
        (II159.raw a (g.columns.block (r z.1)) z.2) := by
    obtain ⟨b,s,o,_,p⟩ := eq z
    have v := congrArg (fun y => y.1.val) p
    have u := congrArg (fun y => y.2.val) p
    simp only [II159.pos] at v u
    unfold f argument obs II159.raw
    simp only [b,s,o,v,u,II159.diff]
    change PowerSeries.expand _ _ (PowerSeries.mk fun i => _ * PowerSeries.coeff i (g.par.raw _ _ _)) = _
    rw [gp]
  have h := select w g.columns ai f fi (fun z => n z.1)
    (fun z => (len z.1).trans_eq (eq z).2.2.2.1.symm)
  simp_rw [E] at h
  exact h
include gp in
theorem starts (ai : Function.Injective (eval₂Hom w.inc (point g.columns w)))
    (b : S → Σ i, G i) (x k n : S → ℕ) (pos : ∀ i, 0 < x i)
    (inj : Function.Injective (fun i => (b i,x i,k i)))
    (active : ∀ i, b i ∈ activeBlocks u) (initial : ∀ i, x i ∈ g.startSet)
    (ord : ∀ i, k i ≤ J) (ln : ∀ i, n i ≤ Nat.log l M + 1) :
    Function.Injective (eval₂Hom w.inc (read (fun z : S × Rect d.P d.Q => n z.1)
      (fun z => F j w (obs _ (pos z.1) (k z.1) (II159.raw a (b z.1) z.2))))) := by
  have pick (i : S) : ∃ r : Fin g.columns.count, g.columns.block r = b i ∧
      g.columns.site r = x i ∧ g.columns.order r = k i ∧ n i ≤ g.columns.len r := by
    obtain ⟨y,hy,le⟩ := II153.start (x i) (initial i) (t.more (b i).1) (Nat.log l M)
    let z : g.Slot := ⟨⟨b i,active i⟩,y,⟨k i,Nat.lt_succ_of_le (ord i)⟩,0,0⟩
    obtain ⟨r,er⟩ := g.enum.surjective z
    refine ⟨r,?_⟩
    simp only [Grid.columns,Grid.lengths]
    rw [er]
    exact ⟨rfl,hy,rfl,(ln i).trans_eq le.symm⟩
  choose r hr using pick
  have B (i) := (hr i).1
  have X (i) := (hr i).2.1
  have O (i) := (hr i).2.2.1
  have h := extract g a gp w ai r (by simp only [B,X,O]; exact inj) n (fun i => (hr i).2.2.2)
  have E (z : S × Rect d.P d.Q) :
      obs _ (g.columns.pos (r z.1)) (g.columns.order (r z.1)) (II159.raw a (g.columns.block (r z.1)) z.2) =
      obs _ (pos z.1) (k z.1) (II159.raw a (b z.1) z.2) := by
    simp only [B,O]
    exact (show ∀ m n (h : 0 < m) (g : 0 < n), m = n → ∀ k y, obs (j:=j) m h k y = obs n g k y from by intros; subst_vars; rfl) _ _ _ _ (X _) _ _
  simp_rw [E] at h
  exact h
end II240
