import CandidateII.Joint.KernelDensity
import CandidateII.Local.Translate

/-!
# A choice of the data in each block (Article II, Lemmas 3.10 and 3.11, `norm:density` and `norm:translate`)

In the article the polynomials `P, Q` of Lemma 3.1, the set of starting sites and the length `N` are chosen for each
block `(c, g)`, and `G` is the product of the groups of the blocks. `Joint.kernels_dense` and `locus_translate` are
stated for one choice for all the blocks. Here the choice depends on the block.

A row of `Φ` at a block has only inputs from the same block, so `G`, `Φ`, `L` and the point `X` are products over the
blocks. `BlockSystem t j C w` contains the data chosen in one block (or in a group of blocks with a common choice):
the list `u` of its observations, the set `T` of tags, the pair `d` of polynomials `(P, Q)`, the bound `J` for the
orders, the grid `g` of sites and lengths, the parameter columns `a` and the reduced rows `r`. The theorems are for a
finite family `S b` of such systems; `Var S` is the set of all the variables.

* `translate_each_block`: **Lemma 3.11**. If the scalar coordinates of `X`, of all the blocks together, are generic,
  then the locus of `X` over `Ω` is invariant under `K_r`.
* `kernels_dense_each_block`: **Lemma 3.10**. `⋃_{r ≥ 1} K_r` is dense in `G`.

`K_r` is the set of the `k` with `(L ∘ σ)^[r] k = 0` (`stepEach`), the Witt sum is `plusEach` and the locus
`locusEach`: the points in `𝓛` where all the polynomials over `Ω` vanish that vanish at `X`.

Difference: the hypotheses are asked at every valid site `(c, m)`, and in the print at the sites of the list. For
Lemma 3.11 they are `a, b ≠ 0`, which depends on `c` and not on `m`. The length of a block is not free: a `Grid` has
`N = 1 + ⌊log_ℓ M⌋` with `M` at least every starting site, and the print has `N = 1 + max i` for the labels `m_0 ℓ^i`.

No external input.
-/

set_option autoImplicit false

noncomputable section
namespace CandidateII.Local
open II105 II106 II108 II150 II151 II153 II154 II155 II156 II157 II159 II161 II162 MvPolynomial
open CandidateII.Joint.Long (NonzeroWeights KernelLocal)
open scoped Classical

variable {K L : Type} [Field K] [CharZero K] [NormedField L]
    {l q : ℕ} [hp : Fact l.Prime] [NormedAlgebra ℚ_[l] L] {I : Type} {G : I → Type}

/-- The data chosen in one block. -/
structure BlockSystem (t : Data l q I G) (j : K →+* L) (N : I → Set (K × K)) (C : Type) [Field C]
    [Algebra (ZMod l) C] (w : Setup C q) where
  (m M J : ℕ)
  u : Fin m → Index q G N
  T : Tags N G
  d : Pair l j T J
  g : Grid t j u M J
  a : Model t d
  gp : g.par = a.par
  r : LocalRows C g.columns.dim
  rep : Represents g a gp r
  co : Coherent w.a.pos a

variable {t : Data l q I G} {j : K →+* L} {N : I → Set (K × K)} {C : Type} [Field C] [Algebra (ZMod l) C]
    {w : Setup C q} {β : Type} (S : β → BlockSystem t j N C w)

/-- All the variables. -/
abbrev Var := Σ b, Fin (S b).g.columns.dim

/-- The argument order of a variable; the variables of order zero are the scalar ones. -/
def orderOf (z : Var S) : ℕ := (S z.1).g.columns.order ((S z.1).g.columns.index z.2).1

/-- The point `X`. -/
def pointEach (z : Var S) : E C := point (S z.1).g.columns w.world z.2

/-- The Witt sum in `G`. -/
def plusEach {A : Type} [CommRing A] (x y : Var S → A) (z : Var S) : A :=
  plus (S z.1).g.columns (fun i => x ⟨z.1, i⟩) (fun i => y ⟨z.1, i⟩) z.2

/-- The map `k ↦ L(σk)`. -/
def stepEach (k : Var S → O C) (z : Var S) : O C :=
  II150.step (S z.1).g.columns w.world ((S z.1).r.sys 0) (fun i => k ⟨z.1, i⟩) z.2

/-- The locus of `X` over `Ω`. -/
def locusEach : Set (Var S → E C) :=
  {z | ∀ P : MvPolynomial (Var S) (O C), eval₂Hom (II155.inc C) (pointEach S) P = 0 → eval₂Hom (II155.inc C) z P = 0}

/-- The scalar projection `πX` is generic over `Ω`. -/
def GenericEach : Prop :=
  ∀ P : MvPolynomial {z : Var S // orderOf S z = 0} (O C), P ≠ 0 →
    eval₂Hom (II155.inc C) (fun z : {z : Var S // orderOf S z = 0} => pointEach S z.val) P ≠ 0

theorem stepEach_iterate (k : Var S → O C) (n : ℕ) (b : β) (i : Fin (S b).g.columns.dim) :
    (stepEach S)^[n] k ⟨b, i⟩ =
      (II150.step (S b).g.columns w.world ((S b).r.sys 0))^[n] (fun i => k ⟨b, i⟩) i := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih]
    rfl

/-! ### Translations -/

section Translations

/-- The translation of polynomials by `k`. -/
def transEach (k : Var S → O C) : MvPolynomial (Var S) (O C) →+* MvPolynomial (Var S) (O C) :=
  (aeval (R := O C) (plusEach S X (MvPolynomial.C ∘ k))).toRingHom

theorem transEach_X (k : Var S → O C) (z : Var S) : transEach S k (X z) = plusEach S X (MvPolynomial.C ∘ k) z :=
  aeval_X _ _

theorem transEach_C (k : Var S → O C) (c : O C) : transEach S k (MvPolynomial.C c) = MvPolynomial.C c :=
  aeval_C _ _

theorem map_plusEach {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (x y : Var S → A) (z : Var S) :
    f (plusEach S x y z) = plusEach S (f ∘ x) (f ∘ y) z :=
  plusMap (S z.1).g.columns f _ _ z.2

theorem eval_transEach (x : Var S → E C) (k : Var S → O C) (P : MvPolynomial (Var S) (O C)) :
    eval₂Hom (II155.inc C) x (transEach S k P) = eval₂Hom (II155.inc C) (plusEach S x (II155.inc C ∘ k)) P := by
  induction P using MvPolynomial.induction_on with
  | C c => rw [transEach_C, eval₂Hom_C, eval₂Hom_C]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p z ih =>
    rw [map_mul, map_mul, map_mul, ih, transEach_X, map_plusEach, eval₂Hom_X']
    congr 2
    · funext i
      exact eval₂Hom_X' _ _ _
    · funext i
      exact eval₂Hom_C _ _ _

theorem transEach_rename (k : Var S → O C) (b : β) (P : Alg (S b).g.columns C) :
    transEach S k (rename (Sigma.mk b) P) =
      rename (Sigma.mk b) (II162.trans (S b).g.columns (fun i => k ⟨b, i⟩) P) := by
  induction P using MvPolynomial.induction_on with
  | C c => rw [rename_C, transEach_C, II162.trans, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_C, algebraMap_eq, rename_C]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i ih =>
    rw [map_mul, map_mul, map_mul, map_mul, ih, rename_X, transEach_X, II162.trans, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, aeval_X]
    congr 1
    have e := plusMap (S b).g.columns (rename (R := O C) (Sigma.mk b : _ → Var S)).toRingHom X
      (MvPolynomial.C ∘ fun i => k ⟨b, i⟩) i
    refine Eq.trans ?_ e.symm
    unfold plusEach
    congr 1
    · funext c
      exact (rename_X _ _).symm
    · funext c
      exact (rename_C _ _).symm

theorem transEach_surjective (k : Var S → O C) : Function.Surjective (transEach S k) := by
  intro P
  induction P using MvPolynomial.induction_on with
  | C c => exact ⟨_, transEach_C S k c⟩
  | add p q hp hq =>
    obtain ⟨x, rfl⟩ := hp
    obtain ⟨y, rfl⟩ := hq
    exact ⟨x + y, map_add _ _ _⟩
  | mul_X p z hp =>
    obtain ⟨x, rfl⟩ := hp
    obtain ⟨b, i⟩ := z
    obtain ⟨y, hy⟩ := surj (S b).g.columns (fun i => k ⟨b, i⟩) (X i)
    refine ⟨x * rename (Sigma.mk b) y, ?_⟩
    rw [map_mul, transEach_rename, hy, rename_X]

/-- A surjective endomorphism of a Noetherian ring that maps an ideal into itself maps no other element into it. -/
theorem mem_of_image_mem {R : Type} [CommRing R] [IsNoetherianRing R] (f : R →+* R) (hf : Function.Surjective f)
    (V : Ideal R) (h : ∀ x ∈ V, f x ∈ V) (x : R) (hx : f x ∈ V) : x ∈ V := by
  have mono : Monotone fun n : ℕ => V.comap (f ^ n) := monotone_nat_of_le_succ fun n y hy => by
    rw [Ideal.mem_comap] at hy ⊢
    rw [pow_succ', RingHom.mul_def, RingHom.comp_apply]
    exact h _ hy
  obtain ⟨n, hn⟩ := monotone_stabilizes_iff_noetherian.mpr (inferInstance : IsNoetherian R R) ⟨_, mono⟩
  have it : Function.Surjective (f ^ n) := by
    rw [RingHom.coe_pow]
    exact hf.iterate n
  obtain ⟨y, rfl⟩ := it x
  have hy : y ∈ V.comap (f ^ (n + 1)) := by
    rw [Ideal.mem_comap, pow_succ', RingHom.mul_def, RingHom.comp_apply]
    exact hx
  have same : V.comap (f ^ n) = V.comap (f ^ (n + 1)) := hn (n + 1) n.le_succ
  exact Ideal.mem_comap.mp (same.symm ▸ hy)

variable [Finite β]

theorem reflectEach (x : Var S → E C) (k : Var S → O C)
    (h : ∀ P, eval₂Hom (II155.inc C) x P = 0 → eval₂Hom (II155.inc C) (plusEach S x (II155.inc C ∘ k)) P = 0)
    (P : MvPolynomial (Var S) (O C)) :
    eval₂Hom (II155.inc C) (plusEach S x (II155.inc C ∘ k)) P = 0 ↔ eval₂Hom (II155.inc C) x P = 0 := by
  refine ⟨fun hP => ?_, h P⟩
  rw [← eval_transEach] at hP
  exact mem_of_image_mem (transEach S k) (transEach_surjective S k) (RingHom.ker (eval₂Hom (II155.inc C) x))
    (fun Q hQ => (eval_transEach S x k Q).trans (h Q hQ)) P hP

end Translations

/-! ### The equation `X = Φ(σX)` for all the blocks -/

/-- The point `Φ(σx)`, for the extension `w.a.τ` of `σ` to `𝓛`. -/
def actEach (x : Var S → E C) (z : Var S) : E C :=
  act (II155.rf C) (S z.1).r (w.a.τ ∘ fun i => x ⟨z.1, i⟩) z.2

/-- Substitution of `Φ(Y)` for the variables, with `σ⁻¹` on the coefficients. -/
def pullEach : MvPolynomial (Var S) (O C) →+* MvPolynomial (Var S) (O C) :=
  eval₂Hom (MvPolynomial.C.comp w.σ.symm.toRingHom) fun z => rename (Sigma.mk z.1) (pull (S z.1).r w (X z.2))

theorem pullEach_X (z : Var S) : pullEach S (X z) = rename (Sigma.mk z.1) (pull (S z.1).r w (X z.2)) :=
  eval₂Hom_X' _ _ _

theorem eval_pullEach (x : Var S → E C) (P : MvPolynomial (Var S) (O C)) :
    w.a.τ (eval₂Hom (II155.inc C) x (pullEach S P)) =
      eval₂Hom (II155.inc C) (actEach S x) P := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    rw [pullEach, eval₂Hom_C, RingHom.comp_apply, eval₂Hom_C, eval₂Hom_C]
    change w.a.τ (inc C (w.σ.symm c)) = inc C c
    rw [← w.comm, RingEquiv.apply_symm_apply]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p z ih =>
    rw [map_mul, map_mul, map_mul, map_mul, ih, pullEach_X]
    congr 1
    have e := pullEval (S z.1).g (S z.1).r w (fun i => x ⟨z.1, i⟩) (X z.2)
    rw [eval₂Hom_X'] at e
    rw [eval₂Hom_X']
    refine Eq.trans ?_ e
    congr 1
    exact eval₂Hom_rename _ _ _ _

/-- The polynomials in the scalar variables. -/
def scalarRing : Subring (MvPolynomial (Var S) (O C)) :=
  (rename (R := O C) (fun z : {z : Var S // orderOf S z = 0} => z.val)).toRingHom.range

theorem scalarRing_C (c : O C) : MvPolynomial.C c ∈ scalarRing S := ⟨MvPolynomial.C c, rename_C _ _⟩

theorem scalarRing_X (z : Var S) (h : orderOf S z = 0) : X z ∈ scalarRing S :=
  ⟨X (⟨z, h⟩ : {z : Var S // orderOf S z = 0}), rename_X _ _⟩

theorem scalarRing_rename (b : β) (P : Alg (S b).g.columns C) (h : P ∈ baseRing (S b).g.columns (O C)) :
    rename (Sigma.mk b) P ∈ scalarRing S := by
  obtain ⟨Q, rfl⟩ := h
  induction Q using MvPolynomial.induction_on with
  | C c =>
    rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, rename_C, rename_C]
    exact scalarRing_C S c
  | add p q hp hq =>
    rw [map_add, map_add]
    exact Subring.add_mem _ hp hq
  | mul_X p k hp =>
    rw [map_mul, map_mul]
    refine Subring.mul_mem _ hp ?_
    rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, rename_X, rename_X]
    exact scalarRing_X S _ k.property

theorem scalarRing_pull (P : MvPolynomial (Var S) (O C)) (h : P ∈ scalarRing S) : pullEach S P ∈ scalarRing S := by
  obtain ⟨Q, rfl⟩ := h
  induction Q using MvPolynomial.induction_on with
  | C c =>
    rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, rename_C, pullEach, eval₂Hom_C]
    exact scalarRing_C S _
  | add p q hp hq =>
    rw [map_add, map_add]
    exact Subring.add_mem _ hp hq
  | mul_X p z hp =>
    rw [map_mul, map_mul]
    refine Subring.mul_mem _ hp ?_
    rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, rename_X, pullEach_X]
    exact scalarRing_rename S _ _ (II162.stable (S z.val.1).g (S z.val.1).a (S z.val.1).gp (S z.val.1).r
      (S z.val.1).rep w _ (x_mem _ _ _ z.property))

theorem scalarRing_generate (P : MvPolynomial (Var S) (O C)) : P ∈ scalarRing S ⊔ Subring.closure
    (Set.range fun z : {z : Var S // orderOf S z ≠ 0} => (X z.val : MvPolynomial (Var S) (O C))) := by
  induction P using MvPolynomial.induction_on with
  | C c => exact (show scalarRing S ≤ _ from le_sup_left) (scalarRing_C S c)
  | add p q hp hq => exact Subring.add_mem _ hp hq
  | mul_X p z ih =>
    refine Subring.mul_mem _ ih ?_
    by_cases h : orderOf S z = 0
    · exact (show scalarRing S ≤ _ from le_sup_left) (scalarRing_X S z h)
    · exact (show Subring.closure (Set.range fun z : {z : Var S // orderOf S z ≠ 0} =>
        (X z.val : MvPolynomial (Var S) (O C))) ≤ _ from le_sup_right) (Subring.subset_closure ⟨⟨z, h⟩, rfl⟩)

variable [CharP C l] [Fintype β]

theorem transferEach (cop : Nat.Coprime q l) (test : NonzeroWeights C t) (gen : GenericEach S) (x : Var S → E C)
    (dest : ∀ P : MvPolynomial (Var S) (O C),
      eval₂Hom (II155.inc C) (actEach S x) P = 0 ↔
        eval₂Hom (II155.inc C) (pointEach S) P = 0) :
    ∀ P : MvPolynomial (Var S) (O C), eval₂Hom (II155.inc C) (pointEach S) P = 0 → eval₂Hom (II155.inc C) x P = 0 := by
  choose W hW using fun b => weights (S b).g.columns
  let Y : {z : Var S // orderOf S z ≠ 0} → MvPolynomial (Var S) (O C) := fun z => X z.val
  refine filtered (scalarRing S) Y (fun z => W z.val.1 z.val.2) (pullEach S) _ _ (scalarRing_generate S)
    (scalarRing_pull S) ?_ ?_ ?_ ?_
  · rintro _ ⟨Q, rfl⟩ z
    have e : eval₂Hom (II155.inc C) (pointEach S)
        ((rename (R := O C) (fun z : {z : Var S // orderOf S z = 0} => z.val)).toRingHom Q) =
        eval₂Hom (II155.inc C) (fun z : {z : Var S // orderOf S z = 0} => pointEach S z.val) Q :=
      eval₂Hom_rename _ _ _ _
    rw [e] at z
    have Q0 : Q = 0 := by
      by_contra hn
      exact gen Q hn z
    rw [Q0, map_zero, map_zero]
  · intro P z
    apply w.a.τ.injective
    rw [map_zero, eval_pullEach]
    have e : actEach S (pointEach S) =
        pointEach S := funext fun z =>
      congrFun (fixed (S z.1).g (S z.1).a (S z.1).gp (S z.1).r (S z.1).rep w (S z.1).co) z.2
    rw [e]
    exact z
  · intro P
    rw [← map_eq_zero_iff w.a.τ w.a.τ.injective, eval_pullEach, dest]
  rintro ⟨⟨b, k⟩, hk⟩
  obtain ⟨u, hu, E⟩ := CandidateII.Joint.Long.II162.linear (S b).g (S b).a (S b).gp (S b).r (S b).rep cop test k hk
  let s := (S b).g.columns
  let f := w.σ.symm.toRingHom.comp (II155.i C)
  let V := scalarRing S ⊔ Subring.closure
    (Y '' {z : {z : Var S // orderOf S z ≠ 0} | W z.val.1 z.val.2 < W b k})
  have sub : scalarRing S ≤ V := le_sup_left
  refine ⟨MvPolynomial.C (f u), rename (Sigma.mk b) (MvPolynomial.map f (aeval (R := RatFunc C)
    (keep s (s.index k).1 (s.index k).2.val C) ((S b).r.coords k))), scalarRing_C S _, ?_, ?_, ?_⟩
  · rw [eval₂Hom_C]
    exact (map_ne_zero _).mpr ((map_ne_zero _).mpr hu)
  · refine masked w _ (lower s (s.index k).1 (s.index k).2.val)
      (V.comap (rename (R := O C) (Sigma.mk b : _ → Var S)).toRingHom) (fun c => ?_) (fun i hi => ?_)
    · rw [Subring.mem_comap, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, rename_C]
      exact sub (scalarRing_C S c)
    · rw [Subring.mem_comap, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, rename_X]
      by_cases h : orderOf S ⟨b, i⟩ = 0
      · exact sub (scalarRing_X S _ h)
      · exact (show Subring.closure _ ≤ V from le_sup_right)
          (Subring.subset_closure ⟨⟨⟨b, i⟩, h⟩, hW b k i hi, rfl⟩)
  · change pullEach S (X ⟨b, k⟩) = _
    rw [pullEach_X, pull, eval₂Hom_X']
    conv_lhs => rw [E, map_add, map_mul, map_C, map_X, map_add, map_mul, rename_C, rename_X]

/-- **Lemma 3.11** (`norm:translate`), with a choice of the data in each block: if the scalar coordinates of `X` are
generic, the locus of `X` over `Ω` is invariant under translation by the kernel `K_n` of the `n`-th iterate. -/
theorem translate_each_block (cop : Nat.Coprime q l)
    (hab : ∀ i m, valid l q m → weightAt w.world m (t.A i) ≠ 0 ∧ weightAt w.world m (t.B i) ≠ 0)
    (gen : GenericEach S) (n : ℕ) (k : Var S → O C) (hk : (stepEach S)^[n] k = 0) (z : Var S → E C) :
    plusEach S z (II155.inc C ∘ k) ∈ locusEach S ↔ z ∈ locusEach S := by
  have test := nonzeroWeights_of_sites w hab
  have H (n : ℕ) (k : Var S → O C) (hk : (stepEach S)^[n] k = 0) (P : MvPolynomial (Var S) (O C)) :
      eval₂Hom (II155.inc C) (plusEach S (pointEach S) (II155.inc C ∘ k)) P = 0 ↔
        eval₂Hom (II155.inc C) (pointEach S) P = 0 := by
    induction n generalizing k P with
    | zero =>
      change k = 0 at hk
      subst hk
      have e : plusEach S (pointEach S) (II155.inc C ∘ (0 : Var S → O C)) = pointEach S := by
        funext z
        have h0 : (fun i => (II155.inc C ∘ (0 : Var S → O C)) ⟨z.1, i⟩) = (0 : Fin (S z.1).g.columns.dim → E C) :=
          funext fun _ => map_zero _
        rw [plusEach, h0, plus_zero]
      rw [e]
    | succ n ih =>
      rw [Function.iterate_succ_apply] at hk
      refine reflectEach S _ _ (transferEach S cop test gen _ fun Q => ?_) P
      have e : actEach S (plusEach S (pointEach S) (II155.inc C ∘ k)) =
          plusEach S (pointEach S) (II155.inc C ∘ stepEach S k) := funext fun z =>
        congrFun (translateAct (S z.1).g (S z.1).a (S z.1).gp (S z.1).r (S z.1).rep w (S z.1).co
          fun i => k ⟨z.1, i⟩) z.2
      rw [e]
      exact ih _ hk Q
  refine ⟨fun hz P hP => ?_, fun hz P hP => ?_⟩
  · obtain ⟨Q, rfl⟩ := transEach_surjective S k P
    rw [eval_transEach] at hP ⊢
    exact hz Q ((H n k hk Q).mp hP)
  · rw [← eval_transEach]
    apply hz
    rw [eval_transEach]
    exact (H n k hk P).mpr hP

/-! ### Density -/

omit [Field K] [CharZero K] [NormedField L] hp [NormedAlgebra ℚ_[l] L] in
/-- A product of dense sets is dense. -/
theorem dense_product {F : Type} [Field F] [Infinite F] (n : β → ℕ) (A : ∀ b, Set (Fin (n b) → F))
    (hA : ∀ b, II150.dense (A b)) (P : MvPolynomial (Σ b, Fin (n b)) F)
    (h : ∀ x : ∀ b, Fin (n b) → F, (∀ b, x b ∈ A b) → eval (fun z : Σ b, Fin (n b) => x z.1 z.2) P = 0) : P = 0 := by
  have H (s : Finset β) : ∀ x : ∀ b, Fin (n b) → F, (∀ b, b ∉ s → x b ∈ A b) →
      eval (fun z : Σ b, Fin (n b) => x z.1 z.2) P = 0 := by
    induction s using Finset.induction_on with
    | empty => exact fun x hx => h x fun b => hx b (Finset.notMem_empty b)
    | insert c s hc ih =>
      intro x hx
      let R : MvPolynomial (Fin (n c)) F := aeval (fun z : Σ b, Fin (n b) =>
        (Function.update (fun b i => MvPolynomial.C (x b i)) c X : ∀ b, Fin (n b) → MvPolynomial (Fin (n c)) F) z.1 z.2) P
      have e (y : Fin (n c) → F) : eval y R = eval (fun z : Σ b, Fin (n b) => Function.update x c y z.1 z.2) P := by
        have gen (g : (Σ b, Fin (n b)) → MvPolynomial (Fin (n c)) F) (Q : MvPolynomial (Σ b, Fin (n b)) F) :
            eval y (aeval g Q) = eval (fun z => eval y (g z)) Q := by
          induction Q using MvPolynomial.induction_on with
          | C a => simp
          | add p q hp hq => simp only [map_add, hp, hq]
          | mul_X p z ih => rw [map_mul, map_mul, map_mul, ih, aeval_X, eval_X]
        rw [gen]
        congr 2
        funext ⟨b, i⟩
        by_cases hb : b = c
        · subst hb
          simp only [Function.update_self, eval_X]
        · simp only [Function.update_of_ne hb, eval_C]
      have R0 : R = 0 := hA c R fun y hy => by
        rw [e]
        refine ih _ fun b hb => ?_
        by_cases hbc : b = c
        · subst hbc
          rwa [Function.update_self]
        · rw [Function.update_of_ne hbc]
          exact hx b fun hm => (Finset.mem_insert.mp hm).elim hbc hb
      have f := e (x c)
      rwa [R0, map_zero, Function.update_eq_self, eq_comm] at f
  refine MvPolynomial.funext fun x => ?_
  rw [map_zero]
  exact H Finset.univ (fun b i => x ⟨b, i⟩) fun b hb => absurd (Finset.mem_univ b) hb

variable [CharP (O C) l] [IsAlgClosed C]

/-- **Lemma 3.10** (`norm:density`), with a choice of the data in each block: the kernels `K_n` of the iterates are dense
in `G`, that is, only the zero polynomial vanishes on all of them. -/
theorem kernels_dense_each_block (cop : Nat.Coprime q l) (loc : KernelLocal t w.world)
    (P : MvPolynomial (Var S) (O C))
    (h : ∀ n : ℕ, 0 < n → ∀ k : Var S → O C, (stepEach S)^[n] k = 0 → eval k P = 0) : P = 0 := by
  refine dense_product _ (fun b => kernels (S b).g.columns w.world ((S b).r.sys 0))
    (fun b => Joint.kernels_dense (S b).g (S b).a (S b).gp (S b).r (S b).rep w cop loc) P fun x hx => ?_
  choose n n0 hn using hx
  refine h (Finset.univ.sup n + 1) (Nat.succ_pos _) _ ?_
  funext z
  obtain ⟨b, i⟩ := z
  rw [stepEach_iterate]
  have zero : II150.step (S b).g.columns w.world ((S b).r.sys 0) 0 = 0 := by
    funext i
    have e : (w.world.σ ∘ (0 : Fin (S b).g.columns.dim → O C)) = 0 := funext fun _ => map_zero _
    simp only [II150.step, e, sub_self]
    exact WittVector.zero_coeff _ _ _
  have le : n b ≤ Finset.univ.sup n + 1 := (Finset.le_sup (Finset.mem_univ b)).trans (Nat.le_succ _)
  obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_le' le
  rw [hc, Function.iterate_add_apply]
  change (II150.step (S b).g.columns w.world ((S b).r.sys 0))^[c]
    ((II150.step (S b).g.columns w.world ((S b).r.sys 0))^[n b] (x b)) i = 0
  rw [hn b, Function.iterate_fixed zero]
  rfl

end CandidateII.Local
