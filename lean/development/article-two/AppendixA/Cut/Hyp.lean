import AppendixA.Cut.Weighted
import AppendixA.HilbertLower.Iso
import AppendixA.HilbertLower.Dim
import AppendixA.HilbertUpper.Upper

/-!
# Run 192 · the eliminant `R` of `X` under `(U, L, Q)` and `deg R ≤ HT`

Corte.md (round 188): the image of `X` under `(U, L, Q)` is a hypersurface `V(R)` with
`deg R ≤ HT`. Here:

* `tele`: with `q = Q mod X ∈ A_{≤T}`, `dim span{xᵅ qʲ : |α| + j ≤ m} ≤ T · h_X(m)`, because
  `A_{≤m} ∩ q·V_{m−1} ⊇ q·A_{≤m−T}` (no graph, no cylinder);
* `eliminant`: the kernel of `C[A, B, S] → A` is `(R)` for a prime `R` (dimension count with
  `A186.dim_succ_le_of_lt`), and `deg R ≤ HT` by `A173.dim_deg_of_bounds`, comparing
  `h_{(R)}(n + e) ≥ e·C(n+d, d)` with `h_{(R)}(m) ≤ T·h_X(m) ≤ HT·C(m+d, d)` (Chardin,
  `A173.hilbertUpper`).
-/

noncomputable section

namespace A192

open MvPolynomial OAI.NumberTheory.Transcendence.PeriodRelations.Groebner A173 A152 A158 A186

section Tele

variable {C : Type*} [Field C] {A : Type*} [CommRing A] [Algebra C A]

lemma fd_productsLe {ι : Type*} [Finite ι] (y : ι → A) (m : ℕ) :
    FiniteDimensional C (productsLe C y m) := by
  have hfg : (Submodule.span C (insert (1 : A) (Set.range y))).FG :=
    Submodule.fg_span ((Set.finite_range y).insert 1)
  exact Module.Finite.iff_fg.mpr (hfg.pow m)

lemma finrank_span_mul [IsDomain A] {q : A} (hq : q ≠ 0) (P : Submodule C A) :
    Module.finrank C (Submodule.span C {q} * P) = Module.finrank C P := by
  rw [span_mul_eq_map]
  have hinj : Function.Injective (LinearMap.mulLeft C q) := fun a b h =>
    mul_left_cancel₀ hq h
  exact (Submodule.equivMapOfInjective _ hinj P).finrank_eq.symm

/-- `yq = (q, y)`; `gen yq = gen y ⊔ span q`. -/
def yq {ι : Type*} (y : ι → A) (q : A) : Option ι → A := fun o => o.elim q y

lemma gen_yq_le {ι : Type*} (y : ι → A) (q : A) :
    gen (k := C) (yq y q) ≤ gen (k := C) y ⊔ Submodule.span C {q} := by
  refine Submodule.span_le.mpr ?_
  rintro _ (rfl | ⟨o, rfl⟩)
  · exact Submodule.mem_sup_left (one_mem_gen y)
  · cases o with
    | none => exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self q)
    | some i => exact Submodule.mem_sup_left (mem_gen y i)

lemma gen_le_yq {ι : Type*} (y : ι → A) (q : A) : gen (k := C) y ≤ gen (k := C) (yq y q) := by
  refine Submodule.span_le.mpr ?_
  rintro _ (rfl | ⟨i, rfl⟩)
  · exact one_mem_gen _
  · exact mem_gen (yq y q) (some i)

lemma span_q_le_yq {ι : Type*} (y : ι → A) (q : A) :
    Submodule.span C {q} ≤ gen (k := C) (yq y q) :=
  Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (mem_gen (yq y q) none))

lemma tele_step {ι : Type*} (y : ι → A) (q : A) (m : ℕ) :
    productsLe C (yq y q) (m + 1) ≤
      productsLe C y (m + 1) ⊔ Submodule.span C {q} * productsLe C (yq y q) m := by
  simp only [A173.productsLe_eq]
  induction m with
  | zero =>
    rw [pow_zero, mul_one, zero_add, pow_one, pow_one]
    exact gen_yq_le y q
  | succ m ih =>
    rw [pow_succ (gen (yq y q)) (m + 1)]
    refine (mul_le_mul' ih (gen_yq_le y q)).trans ?_
    rw [Submodule.sup_mul, Submodule.mul_sup, Submodule.mul_sup]
    refine sup_le (sup_le (le_sup_of_le_left (by rw [← pow_succ])) ?_) (sup_le ?_ ?_)
    · refine le_sup_of_le_right ?_
      rw [mul_comm, pow_succ]
      exact mul_le_mul' le_rfl (mul_le_mul' (pow_le_pow_left' (gen_le_yq y q) m)
        (gen_le_yq y q))
    · refine le_sup_of_le_right ?_
      rw [mul_assoc]
      exact mul_le_mul' le_rfl (by rw [pow_succ]; exact mul_le_mul' le_rfl (gen_le_yq y q))
    · refine le_sup_of_le_right ?_
      rw [mul_assoc, pow_succ]
      exact mul_le_mul' le_rfl (mul_le_mul' le_rfl (span_q_le_yq y q))

/-- `dim span{xᵅ qʲ : |α| + j ≤ m} ≤ T · h(m)` for `0 ≠ q ∈ A_{≤T}`, `T ≥ 1`. -/
theorem tele [IsDomain A] {ι : Type*} [Finite ι] (y : ι → A) {q : A} (hq : q ≠ 0) {T : ℕ}
    (hT : 1 ≤ T) (hqT : q ∈ productsLe C y T) (m : ℕ) :
    Module.finrank C (productsLe C (yq y q) m) ≤ T * Module.finrank C (productsLe C y m) := by
  set h : ℕ → ℕ := fun j => Module.finrank C (productsLe C y j) with hh
  set v : ℕ → ℕ := fun j => Module.finrank C (productsLe C (yq y q) j) with hv
  have hfd := fd_productsLe (C := C) y
  have hfd' := fd_productsLe (C := C) (yq y q)
  have hmono : ∀ {a b}, a ≤ b → h a ≤ h b := fun hab =>
    Submodule.finrank_mono (productsLe_mono y hab)
  have hstep : ∀ m, v (m + 1) + (if T ≤ m + 1 then h (m + 1 - T) else 0) ≤ h (m + 1) + v m := by
    intro m
    set P := productsLe C y (m + 1)
    set Q' := Submodule.span C {q} * productsLe C (yq y q) m
    haveI : FiniteDimensional C Q' := by
      show FiniteDimensional C ↥(Submodule.span C {q} * productsLe C (yq y q) m)
      rw [span_mul_eq_map]; exact Module.Finite.map _ _
    have hP' : Module.finrank C P = h (m + 1) := rfl
    have h1 : v (m + 1) ≤ Module.finrank C ↥(P ⊔ Q') := Submodule.finrank_mono (tele_step y q m)
    have h2 := Submodule.finrank_sup_add_finrank_inf_eq P Q'
    have h3 : Module.finrank C Q' = v m := finrank_span_mul hq _
    split_ifs with hTm
    · have h4 : Submodule.span C {q} * productsLe C y (m + 1 - T) ≤ P ⊓ Q' := by
        refine le_inf ?_ (mul_le_mul' le_rfl ?_)
        · refine (mul_le_mul' (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hqT))
            le_rfl).trans ?_
          rw [A173.productsLe_eq, A173.productsLe_eq, ← pow_add,
            show T + (m + 1 - T) = m + 1 by omega, ← A173.productsLe_eq]
        · exact (productsLe_mono y (show m + 1 - T ≤ m by omega)).trans
            (productsLe_le_of_gen_le (gen_le_yq y q) m)
      have h5 := Submodule.finrank_mono h4
      rw [finrank_span_mul hq] at h5
      have : h (m + 1 - T) = Module.finrank C (productsLe C y (m + 1 - T)) := rfl
      omega
    · omega
  have hS : ∀ m, v m + ∑ j ∈ Finset.range (m + 1 - T), h j ≤ ∑ j ∈ Finset.range (m + 1), h j := by
    intro m
    induction m with
    | zero =>
      rw [show 0 + 1 - T = 0 by omega, Finset.sum_range_zero, add_zero, Finset.sum_range_one]
      show Module.finrank C (productsLe C (yq y q) 0) ≤ Module.finrank C (productsLe C y 0)
      rw [A173.productsLe_eq, A173.productsLe_eq, pow_zero, pow_zero]
    | succ m ih =>
      have := hstep m
      rw [Finset.sum_range_succ _ (m + 1)]
      split_ifs at this with hTm
      · rw [show m + 1 + 1 - T = (m + 1 - T) + 1 by omega, Finset.sum_range_succ]
        omega
      · rw [show m + 1 + 1 - T = 0 by omega, Finset.sum_range_zero]
        rw [show m + 1 - T = 0 by omega, Finset.sum_range_zero] at ih
        omega
  have hsplit := Finset.sum_range_add_sum_Ico h (show m + 1 - T ≤ m + 1 by omega)
  have hIco : ∑ j ∈ Finset.Ico (m + 1 - T) (m + 1), h j ≤ T * h m := by
    refine (Finset.sum_le_card_nsmul _ _ (h m) fun j hj => hmono ?_).trans ?_
    · have := Finset.mem_Ico.mp hj; omega
    · rw [Nat.card_Ico, smul_eq_mul]
      exact Nat.mul_le_mul_right _ (by omega)
  have := hS m
  show v m ≤ T * h m
  omega

end Tele

section Choose

/-- `f(m) = C(m + d + 1, d + 1)`: `f(m) ≥ f(m − e) + e·C(m − e + 1 + d, d)` for `e ≤ m`. -/
lemma choose_tele (d : ℕ) : ∀ e m, e ≤ m →
    (m + (d + 1)).choose (d + 1) ≥ (m - e + (d + 1)).choose (d + 1) +
      e * (m - e + 1 + d).choose d := by
  intro e
  induction e with
  | zero => intro m _; simp
  | succ e ih =>
    intro m hm
    obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ m by omega)
    have h1 := ih m' (by omega)
    have h2 : (m' + 1 + (d + 1)).choose (d + 1) =
        (m' + (d + 1)).choose (d + 1) + (m' + 1 + d).choose d := by
      rw [show m' + 1 + (d + 1) = (m' + 1 + d) + 1 by omega, Nat.choose_succ_succ',
        show m' + 1 + d = m' + (d + 1) by omega, add_comm]
    have h3 : (m' - e + 1 + d).choose d ≤ (m' + 1 + d).choose d :=
      Nat.choose_le_choose _ (by omega)
    rw [h2, show m' + 1 - (e + 1) = m' - e by omega,
      show m' - e + 1 + d = m' + 1 - (e + 1) + 1 + d by omega] at *
    nlinarith

end Choose

section Eliminant

variable {C : Type*} [Field C] {σ : Type*}

lemma aeval_mk_eq_phiP {e : ℕ} (W : Fin e → MvPolynomial σ C) (X : Ideal (MvPolynomial σ C)) :
    (aeval (fun j => Ideal.Quotient.mk X (W j)) :
      MvPolynomial (Fin e) C →ₐ[C] MvPolynomial σ C ⧸ X).toRingHom = phiP W X := by
  refine MvPolynomial.ringHom_ext (fun c => ?_) (fun j => ?_)
  · simp [phiP]; rfl
  · simp [phiP]

/-- `h_{ker}(m)` is the dimension of the image of `C[t]_{≤m}`. -/
lemma hilb_ker {B : Type*} [CommRing B] [Algebra C B] {e : ℕ} (z : Fin e → B) (m : ℕ) :
    hilb (RingHom.ker (aeval z : MvPolynomial (Fin e) C →ₐ[C] B).toRingHom) m =
      Module.finrank C (productsLe C z m) := by
  set φ := (aeval z : MvPolynomial (Fin e) C →ₐ[C] B)
  set P := RingHom.ker φ.toRingHom
  let κ : (MvPolynomial (Fin e) C ⧸ P) →ₐ[C] B := Ideal.Quotient.liftₐ P φ (fun a ha => ha)
  have hκ : Function.Injective κ := by
    intro a b hab
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
    rw [Ideal.Quotient.eq]
    show φ (a - b) = 0
    rw [map_sub]
    exact sub_eq_zero.mpr hab
  have hcomp : κ.toLinearMap.comp (Ideal.Quotient.mkₐ C P).toLinearMap = φ.toLinearMap := by
    ext a; rfl
  unfold hilb
  rw [← map_restrict, ← hcomp, Submodule.map_comp]
  exact (Submodule.equivMapOfInjective _ hκ _).finrank_eq


/-- `h_{(R)}(m) + dim((R) ∩ C[t]_{≤m}) = dim C[t]_{≤m}`. -/
lemma hilb_add_inf {τ : Type*} [Fintype τ] (I : Ideal (MvPolynomial τ C)) (m : ℕ) :
    hilb I m + Module.finrank C ↥(restrictTotalDegree τ C m ⊓ I.restrictScalars C) =
      Module.finrank C (restrictTotalDegree τ C m) := by
  set p := restrictTotalDegree τ C m
  set f := (Ideal.Quotient.mkₐ C I).toLinearMap
  have h := LinearMap.finrank_range_add_finrank_ker (f.domRestrict p)
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict] at h
  have hk : LinearMap.ker f = I.restrictScalars C := by
    ext x; simp [f, Ideal.Quotient.eq_zero_iff_mem]
  rw [hk] at h
  have hinj : Function.Injective p.subtype := Subtype.val_injective
  have he := (Submodule.equivMapOfInjective _ hinj (Submodule.comap p.subtype
    (I.restrictScalars C))).finrank_eq
  rw [Submodule.map_comap_subtype] at he
  unfold hilb
  rw [← he]
  exact h

/-- Lower bound for a principal prime: `h_{(R)}(n + e) ≥ e·C(n+d, d)`, `e = deg R ≥ 1`. -/
lemma hilb_principal_low {d : ℕ} {R : MvPolynomial (Fin (d + 1)) C} {P : Ideal _}
    (hR : Prime R) {e : ℕ} (he : e = R.totalDegree) (hP : P = Ideal.span {R})
    (n : ℕ) : e * (n + d).choose d ≤ hilb P (n + e) := by
  have h := hilb_add_inf P (n + e)
  have hle : restrictTotalDegree (Fin (d + 1)) C (n + e) ⊓ P.restrictScalars C ≤
      (restrictTotalDegree (Fin (d + 1)) C n).map (LinearMap.mulLeft C R) := by
    rintro x ⟨hx, hxP⟩
    rw [hP] at hxP
    obtain ⟨g, rfl⟩ := Ideal.mem_span_singleton'.mp hxP
    refine ⟨g, ?_, by simp [mul_comm]⟩
    rw [SetLike.mem_coe, mem_restrictTotalDegree] at hx ⊢
    by_cases hg : g = 0
    · simp [hg]
    · rw [totalDegree_mul_of_isDomain hg hR.ne_zero] at hx
      omega
  have h1 := (Submodule.finrank_mono hle).trans (Submodule.finrank_map_le _ _)
  rw [A173.finrank_restrict] at h h1
  rw [Nat.card_eq_fintype_card, Fintype.card_fin] at h1
  rw [Nat.card_eq_fintype_card, Fintype.card_fin] at h
  have h2 := choose_tele d e (n + e) (by omega)
  rw [show n + e - e = n by omega] at h2
  have h3 : (n + d).choose d ≤ (n + 1 + d).choose d := Nat.choose_le_choose _ (by omega)
  have h4 := Nat.mul_le_mul_left e h3
  omega

/-- **The eliminant.** For `X` prime of dimension `d` and degree `H`, `(U, L)` given by
linear `w : Fin d → C[x]` covering `C[x]/X` gradedly, and `Q ∉ X` of degree `≤ T`,
the kernel of `C[t₀, …, t_d] → C[x]/X`, `t ↦ (w, Q)`, is `(R)` with `deg R ≤ HT`. -/
theorem eliminant [Fintype σ] [IsAlgClosed C] {X : Ideal (MvPolynomial σ C)} (hX : X.IsPrime) {d : ℕ}
    (hd : dim X = d) {H T : ℕ} (hH : deg X = H) (hT : 1 ≤ T) {Q : MvPolynomial σ C}
    (hQ : Q ∉ X) (hQT : Q.totalDegree ≤ T) (w : Fin d → MvPolynomial σ C)
    (hw : ∀ j, (w j).totalDegree ≤ 1)
    (hcov : GCover C (coord X) (fun j => Ideal.Quotient.mk X (w j))) :
    ∃ R : MvPolynomial (Fin (d + 1)) C,
      RingHom.ker (phiP (Fin.snoc w Q : Fin (d + 1) → MvPolynomial σ C) X) = Ideal.span {R} ∧
      Prime R ∧ R.totalDegree ≤ H * T := by
  classical
  set W : Fin (d + 1) → MvPolynomial σ C := Fin.snoc w Q with hW
  set Aq := MvPolynomial σ C ⧸ X
  set z : Fin (d + 1) → Aq := fun j => Ideal.Quotient.mk X (W j) with hz
  set P := RingHom.ker (phiP W X) with hP
  have hPz : P = RingHom.ker (aeval z : MvPolynomial (Fin (d + 1)) C →ₐ[C] Aq).toRingHom := by
    rw [hP, ← aeval_mk_eq_phiP]
  -- integrality and dimension
  have hzc : ∀ j, z (Fin.castSucc j) = Ideal.Quotient.mk X (w j) := fun j => by
    simp [hz, hW]
  have hgen : gen (k := C) (fun j => Ideal.Quotient.mk X (w j)) ≤ gen (k := C) z := by
    refine Submodule.span_le.mpr ?_
    rintro _ (rfl | ⟨j, rfl⟩)
    · exact one_mem_gen z
    · show Ideal.Quotient.mk X (w j) ∈ _
      rw [← hzc]; exact mem_gen z _
  obtain ⟨G, hG⟩ := (hcov.mono_right hgen).cover
  have hyall : ∀ a : Aq, ∃ m, a ∈ productsLe C (coord X) m := fun a => by
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective a
    exact ⟨_, mem_productsLe_coord X r⟩
  have hint0 := isIntegral_cover (coord X) hyall z G hG
  have hint : ∀ a : Aq, (phiP W X).IsIntegralElem a := fun a => by
    have := hint0 a
    rwa [aeval_mk_eq_phiP] at this
  have hdimP : ringKrullDim (MvPolynomial (Fin (d + 1)) C ⧸ P) = d := by
    rw [← dim_eq_of_integral W X hX.ne_top hint]
    exact hd
  have hPp : P.IsPrime := RingHom.ker_isPrime _
  have hbot : ringKrullDim (MvPolynomial (Fin (d + 1)) C ⧸ (⊥ : Ideal (MvPolynomial (Fin (d + 1)) C))) = (d + 1 : ℕ) := by
    rw [ringKrullDim_eq_of_ringEquiv (RingEquiv.quotientBot _), dim_mvPolynomial_fin]
  have hP0 : P ≠ ⊥ := by
    intro h0
    rw [h0, hbot] at hdimP
    have : ((d + 1 : ℕ) : WithBot ℕ∞) = ((d : ℕ) : WithBot ℕ∞) := hdimP
    have := (WithBot.coe_eq_coe.mp this)
    norm_cast at this
    omega
  obtain ⟨R, hRP, hRp⟩ := Ideal.IsPrime.exists_mem_prime_of_ne_bot hPp hP0
  have hRsp : (Ideal.span {R}).IsPrime := (Ideal.span_singleton_prime hRp.ne_zero).mpr hRp
  have hPR : P = Ideal.span {R} := by
    by_contra hne
    have hlt : Ideal.span {R} < P :=
      lt_of_le_of_ne ((Ideal.span_singleton_le_iff_mem _).mpr hRP) (Ne.symm hne)
    have h1 := dim_succ_le_of_lt hlt
    have hlt0 : (⊥ : Ideal (MvPolynomial (Fin (d + 1)) C)) < Ideal.span {R} := by
      refine bot_lt_iff_ne_bot.mpr ?_
      rw [Ne, Ideal.span_singleton_eq_bot]; exact hRp.ne_zero
    haveI : (⊥ : Ideal (MvPolynomial (Fin (d + 1)) C)).IsPrime := Ideal.isPrime_bot
    have h2 := dim_succ_le_of_lt hlt0
    rw [hdimP] at h1
    rw [hbot] at h2
    have h3 := (add_le_add h1 (le_refl 1)).trans h2
    have : ((d + 1 + 1 : ℕ) : WithBot ℕ∞) ≤ ((d + 1 : ℕ) : WithBot ℕ∞) := by
      exact_mod_cast h3
    have := WithBot.coe_le_coe.mp this
    norm_cast at this
    omega
  refine ⟨R, hPR, hRp, ?_⟩
  -- the degree
  set e := R.totalDegree with he
  have he1 : 1 ≤ e := by
    by_contra h0
    push Not at h0
    have : R.totalDegree = 0 := by omega
    obtain ⟨x, hx⟩ : ∃ x, R = MvPolynomial.C x := ⟨_, totalDegree_eq_zero_iff_eq_C.mp this⟩
    have hx0 : x ≠ 0 := by rintro rfl; exact hRp.ne_zero (by rw [hx, map_zero])
    exact hRp.not_isUnit (by
      rw [hx]; exact (isUnit_iff_ne_zero.mpr hx0).map (MvPolynomial.C : C →+* MvPolynomial _ C))
  have hq0 : Ideal.Quotient.mk X Q ≠ 0 := by rwa [Ne, Ideal.Quotient.eq_zero_iff_mem]
  have hqT : Ideal.Quotient.mk X Q ∈ productsLe C (coord X) T :=
    productsLe_mono _ hQT (mem_productsLe_coord X Q)
  have hup : ∀ m : ℕ, (hilb P m : ℚ) ≤ ((H * T * (m + e + d).choose d : ℕ) : ℚ) := by
    intro m
    have h1 : hilb P m ≤ T * hilb X m := by
      rw [hPz, hilb_ker, hilb_eq]
      refine le_trans (Submodule.finrank_mono ?_) (tele (coord X) hq0 hT hqT m)
      · haveI := fd_productsLe (C := C) (yq (coord X) (Ideal.Quotient.mk X Q)) m
        refine productsLe_le_of_gen_le (Submodule.span_le.mpr ?_) m
        rintro _ (rfl | ⟨j, rfl⟩)
        · exact one_mem_gen _
        · induction j using Fin.lastCases with
          | last =>
            show Ideal.Quotient.mk X (W (Fin.last d)) ∈ _
            rw [hW, Fin.snoc_last]
            exact mem_gen (yq (coord X) _) none
          | cast j =>
            rw [hzc]
            have h1 := productsLe_mono (coord X) (hw j) (mem_productsLe_coord X (w j))
            rw [A173.productsLe_eq, pow_one] at h1
            exact gen_le_yq (C := C) _ _ h1
    have h2 := A173.hilbertUpper C σ X d hX hd m
    rw [hH] at h2
    have h3 : (m + d).choose d ≤ (m + e + d).choose d := Nat.choose_le_choose _ (by omega)
    have h4 : hilb X m ≤ H * (m + d).choose d := by exact_mod_cast h2
    have h5 : hilb P m ≤ H * T * (m + e + d).choose d :=
      calc hilb P m ≤ T * hilb X m := h1
        _ ≤ T * (H * (m + d).choose d) := Nat.mul_le_mul_left _ h4
        _ = H * T * (m + d).choose d := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ h3
    exact_mod_cast h5
  have hlow : ∀ n : ℕ, ((e * (n + d).choose d : ℕ) : ℚ) ≤ hilb P (n + e) := by
    intro n
    exact_mod_cast hilb_principal_low hRp he hPR n
  obtain ⟨-, h1, h2⟩ := dim_deg_of_bounds hPp he1 hlow hup
  have : (e : ℚ) ≤ (H * T : ℕ) := h1.trans h2
  exact_mod_cast this

end Eliminant

end A192
