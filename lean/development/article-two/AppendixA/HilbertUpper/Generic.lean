import AppendixA.HilbertUpper.Base
import AppendixA.HilbertUpper.Chardin

/-!
# Generic sections (Lemma A.5, upper bound)

`B = k[σ]/X`, `τ_0, …, τ_{d-1}` the linear forms of `A173.base`, `ū_i = Σ_l λ_i^l τ_l` and
`K = k(a_0, …, a_{M-1})`. For `D ⊆ {0, …, M-1}` the ideal `P_D ⊂ K[σ]` is the kernel of
`K[σ] → Frac(B[X_0, …, X_{M-1}])`, `x ↦ y`, `a_i ↦ ū_i` (`i ∈ D`), `a_i ↦ X_i` (`i ∉ D`): the
section of `X ⊗ K` by the hyperplanes `ū_i = a_i`, `i ∈ D`. These are the "sections by all
`d`-subsets of `m + d` general hyperplanes" of mult.tex 333–359.
-/

universe u v

namespace A173

open MvPolynomial A152 A158 A160 A163 OAI.NumberTheory.Transcendence.PeriodRelations.Groebner

noncomputable section

section Generic

variable {k : Type u} [Field k] {σ : Type v} (I : Ideal (MvPolynomial σ k))
  [I.IsPrime] {d : ℕ} (τ : Fin d → MvPolynomial σ k ⧸ I) (lam : ℕ → k) (M : ℕ)

local notation "Bq" => MvPolynomial σ k ⧸ I
local notation "ka" => MvPolynomial (Fin M) k
local notation "Kf" => FractionRing (MvPolynomial (Fin M) k)
local notation "Ba" => MvPolynomial (Fin M) (MvPolynomial σ k ⧸ I)
local notation "Om" => FractionRing (MvPolynomial (Fin M) (MvPolynomial σ k ⧸ I))

/-- The specialisation values `ū_i`, `i < M`. -/
def uu (i : Fin M) : Bq := ubar τ lam i

/-- The specialisation `k[a] → B[X] → Frac B[X]` is injective. -/
def HInj (D : Finset (Fin M)) : Prop :=
  Function.Injective ((algebraMap Ba Om).comp (kap0 (k := k) D (uu I τ lam M)).toRingHom)

/-- `K → Frac B[X]`, `a_i ↦ ū_i` (`i ∈ D`), `a_i ↦ X_i` (`i ∉ D`). -/
def kap (D : Finset (Fin M)) (h : HInj I τ lam M D) : Kf →+* Om := IsFractionRing.lift h

/-- `K[σ] → Frac B[X]`, `x_s ↦ y_s`. -/
def psi (D : Finset (Fin M)) (h : HInj I τ lam M D) : MvPolynomial σ Kf →+* Om :=
  eval₂Hom (kap I τ lam M D h) fun s => algebraMap Ba Om (C (coord I s))

open Classical in
/-- The generic section `P_D`. -/
def fam (D : Finset (Fin M)) : Ideal (MvPolynomial σ Kf) :=
  if h : HInj I τ lam M D then RingHom.ker (psi I τ lam M D h) else ⊤

/-- `B[X] → B[X]` over `B`, `X_i ↦ ū_i`. -/
def theta (i : Fin M) : Ba →ₐ[Bq] Ba :=
  aeval fun j => if j = i then C (uu I τ lam M i) else MvPolynomial.X j

/-- `k[a][σ] → B[X]`, the polynomial form of `psi`. -/
def Phi (D : Finset (Fin M)) : MvPolynomial σ ka →+* Ba :=
  eval₂Hom (kap0 (k := k) D (uu I τ lam M)).toRingHom fun s => C (coord I s)

variable {I τ lam M}

lemma fam_eq {D : Finset (Fin M)} (h : HInj I τ lam M D) :
    fam I τ lam M D = RingHom.ker (psi I τ lam M D h) := by
  classical
  unfold fam
  rw [dif_pos h]

lemma kap_algebraMap {D : Finset (Fin M)} (h : HInj I τ lam M D) (a : ka) :
    kap I τ lam M D h (algebraMap ka Kf a) =
      algebraMap Ba Om (kap0 (k := k) D (uu I τ lam M) a) :=
  IsFractionRing.lift_algebraMap h a

lemma kap_k {D : Finset (Fin M)} (h : HInj I τ lam M D) (c : k) :
    kap I τ lam M D h (algebraMap k Kf c) = algebraMap Ba Om (C (algebraMap k Bq c)) := by
  rw [IsScalarTower.algebraMap_apply k ka Kf, kap_algebraMap, AlgHom.commutes,
    MvPolynomial.algebraMap_apply]

lemma psi_C {D : Finset (Fin M)} (h : HInj I τ lam M D) (x : Kf) :
    psi I τ lam M D h (C x) = kap I τ lam M D h x :=
  eval₂Hom_C _ _ _

lemma psi_X {D : Finset (Fin M)} (h : HInj I τ lam M D) (s : σ) :
    psi I τ lam M D h (MvPolynomial.X s) = algebraMap Ba Om (C (coord I s)) :=
  eval₂Hom_X' _ _ _

lemma psi_map_k {D : Finset (Fin M)} (h : HInj I τ lam M D) (p : MvPolynomial σ k) :
    psi I τ lam M D h (map (algebraMap k Kf) p) =
      algebraMap Ba Om (C (Ideal.Quotient.mk I p)) := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    rw [map_C, psi_C, kap_k]
    rfl
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add, map_add, map_add]
  | mul_X p s hp =>
    rw [map_mul, map_mul, hp, map_X, psi_X, map_mul, map_mul, map_mul]
    rfl

lemma psi_map_ka {D : Finset (Fin M)} (h : HInj I τ lam M D) (p : MvPolynomial σ ka) :
    psi I τ lam M D h (map (algebraMap ka Kf) p) = algebraMap Ba Om (Phi I τ lam M D p) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [map_C, psi_C, kap_algebraMap]
    simp only [Phi, eval₂Hom_C]
    rfl
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add, map_add]
  | mul_X p s hp =>
    rw [map_mul, map_mul, hp, map_X, psi_X, map_mul, map_mul]
    simp only [Phi, eval₂Hom_X']

lemma theta_C (i : Fin M) (b : Bq) : theta I τ lam M i (C b) = C b := by
  rw [theta, ← MvPolynomial.algebraMap_eq, AlgHom.commutes]

lemma theta_kap0_X (D : Finset (Fin M)) (i j : Fin M) :
    theta I τ lam M i (kap0 (k := k) D (uu I τ lam M) (MvPolynomial.X j)) =
      kap0 (k := k) (insert i D) (uu I τ lam M) (MvPolynomial.X j) := by
  classical
  simp only [kap0, aeval_X]
  by_cases hjD : j ∈ D
  · rw [if_pos hjD, if_pos (Finset.mem_insert_of_mem hjD), theta_C]
  · rw [if_neg hjD]
    by_cases hji : j = i
    · subst hji
      rw [if_pos (Finset.mem_insert_self _ _), theta, aeval_X, if_pos rfl]
    · rw [if_neg (by simp [hjD, hji]), theta, aeval_X, if_neg hji]

/-- `θ_i ∘ κ_D = κ_{D ∪ i}`. -/
lemma theta_kap0 (D : Finset (Fin M)) (i : Fin M) (a : ka) :
    theta I τ lam M i (kap0 (k := k) D (uu I τ lam M) a) =
      kap0 (k := k) (insert i D) (uu I τ lam M) a := by
  have : ((theta I τ lam M i).restrictScalars k).comp (kap0 (k := k) D (uu I τ lam M)) =
      kap0 (k := k) (insert i D) (uu I τ lam M) :=
    algHom_ext fun j => theta_kap0_X D i j
  exact congrArg (fun f => f a) this

lemma Phi_insert (D : Finset (Fin M)) (i : Fin M) (p : MvPolynomial σ ka) :
    Phi I τ lam M (insert i D) p = theta I τ lam M i (Phi I τ lam M D p) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    simp only [Phi, eval₂Hom_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rw [theta_kap0]
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add]
  | mul_X p s hp =>
    rw [map_mul, map_mul, hp, map_mul]
    simp only [Phi, eval₂Hom_X', theta_C]

/-- The extra nodes `M, M+1, …` followed by the nodes of `D`. -/
def nodes (D : Finset (Fin M)) (e : ℕ) : Fin e ⊕ {i // i ∈ D} → ℕ :=
  Sum.elim (fun j => M + j) fun i => (i.1 : ℕ)

lemma nodes_injective (D : Finset (Fin M)) (e : ℕ) : Function.Injective (nodes (M := M) D e) := by
  rintro (j | i) (j' | i') h <;> simp only [nodes, Sum.elim_inl, Sum.elim_inr] at h
  · exact congrArg Sum.inl (Fin.ext (by omega))
  · exact absurd h (by have := i'.1.isLt; omega)
  · exact absurd h (by have := i.1.isLt; omega)
  · exact congrArg Sum.inr (Subtype.ext (Fin.ext h))

lemma card_nodes (D : Finset (Fin M)) (hD : D.card ≤ d) :
    Fintype.card (Fin (d - D.card) ⊕ {i // i ∈ D}) = d := by
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_coe]
  omega

variable (τ lam M) in
/-- The extra generic coordinates `w_j = ū_{M+j}`. -/
def ww (e : ℕ) (j : Fin e) : Bq := ubar τ lam (M + j)

lemma elim_eq (D : Finset (Fin M)) (e : ℕ) :
    (Sum.elim (ww τ lam M e) fun i : {i // i ∈ D} => uu I τ lam M i) =
      ubar τ lam ∘ nodes D e := by
  funext v
  rcases v with j | i <;> rfl

lemma indD (hlam : Function.Injective lam) (D : Finset (Fin M)) (hD : D.card ≤ d) {ι : Type*}
    {S : Finset ι} {b : ι → Bq} (h : IndP (F := k) τ S b) :
    IndP (F := k) (Sum.elim (ww τ lam M (d - D.card)) fun i : {i // i ∈ D} => uu I τ lam M i)
      S b := by
  rw [elim_eq]
  exact vandermonde_indP τ hlam (card_nodes D hD) (nodes_injective D _) h

lemma kap0_injective (hlam : Function.Injective lam) (D : Finset (Fin M)) (hD : D.card ≤ d)
    {ι : Type*} {S : Finset ι} {b : ι → Bq} (hS : S.Nonempty) (h : IndP (F := k) τ S b) :
    Function.Injective (kap0 (k := k) D (uu I τ lam M)) := by
  classical
  rw [injective_iff_map_eq_zero]
  intro r hr
  obtain ⟨b₀, hb₀⟩ := hS
  have := extract D (uu I τ lam M) (ww τ lam M (d - D.card)) S b (indD hlam D hD h)
    (fun μ => if μ = b₀ then C r else 0) (by
      rw [Finset.sum_eq_single b₀]
      · simp only [if_true, eval₂_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hr, zero_mul]
      · intro μ _ hμ
        simp only [hμ, if_false, eval₂_zero, zero_mul]
      · intro h'
        exact absurd hb₀ h') b₀ hb₀
  simp only [if_true] at this
  exact C_injective _ _ (this.trans (map_zero C).symm)

lemma hinj (hlam : Function.Injective lam) (D : Finset (Fin M)) (hD : D.card ≤ d)
    {ι : Type*} {S : Finset ι} {b : ι → Bq} (hS : S.Nonempty) (h : IndP (F := k) τ S b) :
    HInj I τ lam M D :=
  (IsFractionRing.injective Ba Om).comp (kap0_injective hlam D hD hS h)

section PerD

variable {D : Finset (Fin M)} (h : HInj I τ lam M D)

local notation "Qd" => RingHom.ker (psi I τ lam M D h)
local notation "Rd" => MvPolynomial σ Kf ⧸ RingHom.ker (psi I τ lam M D h)

/-- `R_D = K[σ]/P_D ↪ Frac B[X]`. -/
def phi : Rd →+* Om := RingHom.kerLift (psi I τ lam M D h)

lemma phi_mk (p : MvPolynomial σ Kf) : phi h (Ideal.Quotient.mk Qd p) = psi I τ lam M D h p :=
  RingHom.kerLift_mk _ _

lemma phi_injective : Function.Injective (phi h) := RingHom.kerLift_injective _

lemma phi_algebraMap (x : Kf) : phi h (algebraMap Kf Rd x) = kap I τ lam M D h x := by
  rw [← Ideal.Quotient.mk_algebraMap, phi_mk, MvPolynomial.algebraMap_eq, psi_C]

lemma aeval_coord_k (p : MvPolynomial σ k) :
    aeval (coord Qd) p = Ideal.Quotient.mk Qd (map (algebraMap k Kf) p) := by
  rw [← aeval_map_algebraMap Kf, aeval_coord_apply]

/-- `B → R_D`, `y ↦ y`. -/
def pi : @AlgHom k Bq Rd _ CommRing.toCommSemiring.toSemiring CommRing.toCommSemiring.toSemiring
    _ _ :=
  Ideal.Quotient.liftₐ I (aeval (coord Qd)) fun a ha => by
    apply phi_injective h
    rw [map_zero, aeval_coord_k, phi_mk, psi_map_k, Ideal.Quotient.eq_zero_iff_mem.mpr ha,
      map_zero, map_zero]

lemma pi_mk (p : MvPolynomial σ k) : pi h (Ideal.Quotient.mk I p) = aeval (coord Qd) p :=
  rfl

lemma phi_pi (b : Bq) : phi h (pi h b) = algebraMap Ba Om (C b) := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective b
  rw [pi_mk, aeval_coord_k, phi_mk, psi_map_k]

lemma pi_injective : Function.Injective (pi h) := by
  rw [injective_iff_map_eq_zero]
  intro b hb
  have h1 := phi_pi h b
  rw [hb, map_zero] at h1
  have h2 : C b = (0 : Ba) := IsFractionRing.injective Ba Om (by rw [← h1, map_zero])
  exact C_injective _ _ (h2.trans (map_zero C).symm)

lemma pi_coord : pi h ∘ coord I = coord Qd := by
  funext s
  rw [Function.comp_apply, coord, pi_mk, aeval_X]

lemma pi_uu {i : Fin M} (hi : i ∈ D) :
    pi h (uu I τ lam M i) = algebraMap Kf Rd (algebraMap ka Kf (MvPolynomial.X i)) := by
  apply phi_injective h
  rw [phi_pi, phi_algebraMap, kap_algebraMap]
  simp only [kap0, aeval_X, if_pos hi]

lemma phi_aeval {τ' : Type*} (w : τ' → Bq) (q : MvPolynomial τ' ka) :
    phi h (aeval (pi h ∘ w) (map (algebraMap ka Kf) q)) =
      algebraMap Ba Om (eval₂ (kap0 (k := k) D (uu I τ lam M)).toRingHom (fun j => C (w j)) q) := by
  induction q using MvPolynomial.induction_on with
  | C a =>
    rw [map_C, aeval_C, phi_algebraMap, kap_algebraMap, eval₂_C]
    rfl
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq, eval₂_add, map_add]
  | mul_X p j hp =>
    rw [map_mul, map_mul, map_mul, hp, map_X, aeval_X, Function.comp_apply, phi_pi, eval₂_mul,
      eval₂_X, map_mul]

/-- Independence over `k[w, ū_D]` in `B` gives independence over `K[w]` in `R_D`. -/
lemma indP_R {τ' ι : Type*} (w : τ' → Bq) (S : Finset ι) (b : ι → Bq)
    (hind : IndP (F := k) (Sum.elim w fun i : {i // i ∈ D} => uu I τ lam M i) S b) :
    IndP (F := Kf) (pi h ∘ w) S (pi h ∘ b) :=
  indP_of_frac (A := ka) _ S _ fun q hq => extract D _ w S b hind q (by
    apply IsFractionRing.injective Ba Om
    rw [map_zero, map_sum, ← map_zero (phi h), ← hq, map_sum]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [map_mul, map_mul, phi_aeval, Function.comp_apply, phi_pi])

/-- `ū_i ∈ k[y]_{≤1}`. -/
lemma ubar_mem (hτs : ∀ l, τ l ∈ Submodule.span k (Set.range (coord I))) (i : ℕ) :
    ubar τ lam i ∈ productsLe k (coord I) 1 :=
  Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (span_coord_le I (hτs l))

/-- mult.tex 333–359: the generic section `P_D` has dimension `d - #D` and degree `#S = deg X`. -/
theorem rank_D [Fintype σ] (hlam : Function.Injective lam) (hD : D.card ≤ d)
    {S : Finset Bq} {Δ : Bq} {c : ℕ}
    (hτs : ∀ l, τ l ∈ Submodule.span k (Set.range (coord I))) (hSind : IndP (F := k) τ S id)
    (hΔ : Δ ≠ 0) (hb : ∀ b ∈ S, b ∈ productsLe k (coord I) c)
    (hU : ∀ m, (productsLe k (coord I) m).map (LinearMap.mulLeft k Δ) ≤
      S.sup fun b => (productsLe k τ (m + c)).map (LinearMap.mulLeft k b))
    (hS : 1 ≤ S.card) :
    dimN Qd = d - D.card ∧ deg Qd = S.card := by
  have hQ : (RingHom.ker (psi I τ lam M D h)).IsPrime := RingHom.ker_isPrime _
  set e := d - D.card
  set z : Fin e → Rd := pi h ∘ ww τ lam M e with hzdef
  have hz : ∀ j, z j ∈ productsLe Kf (coord Qd) 1 := by
    intro j
    have := map_mem_productsLe (K := Kf) (R := Bq) (R' := Rd) (pi h) (coord I)
      (ubar_mem (lam := lam) hτs (M + j))
    rw [pi_coord] at this
    exact this
  have hbR : ∀ b ∈ S, pi h b ∈ productsLe Kf (coord Qd) c := by
    intro b hb'
    have := map_mem_productsLe (K := Kf) (R := Bq) (R' := Rd) (pi h) (coord I) (hb b hb')
    rw [pi_coord] at this
    exact this
  have hind : IndP (F := Kf) z S (pi h ∘ id) :=
    indP_R h _ S id (indD hlam D hD hSind)
  have hδ : pi h Δ ≠ 0 := fun h0 => hΔ (pi_injective h (h0.trans (map_zero _).symm))
  -- the coordinates `τ_l` are affine in `z` over `K`
  have hF1 : ∀ l, (pi h ∘ τ) l ∈ productsLe Kf z 1 := by
    intro l
    have hsp := vandermonde_span τ hlam (card_nodes D hD) (nodes_injective D e) l
    have hle : Submodule.span k (Set.range (ubar τ lam ∘ nodes D e)) ≤
        ((productsLe Kf z 1).restrictScalars k).comap (pi h).toLinearMap := by
      rw [Submodule.span_le]
      rintro _ ⟨v, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_comap, AlgHom.toLinearMap_apply,
        Submodule.restrictScalars_mem, productsLe_eq, pow_one]
      rcases v with j | i
      · exact mem_gen z j
      · have : (ubar τ lam ∘ nodes D e) (Sum.inr i) = uu I τ lam M i.1 := rfl
        rw [this, pi_uu h i.2, Algebra.algebraMap_eq_smul_one]
        exact Submodule.smul_mem _ _ (one_mem_gen z)
    exact hle hsp
  have htr : ∀ n t, t ∈ productsLe k τ n → pi h t ∈ productsLe Kf z n := by
    intro n t ht
    have h1 := map_mem_productsLe (K := Kf) (R := Bq) (R' := Rd) (pi h) τ ht
    have h2 := productsLe_le_of_mem hF1 n
    exact h2 h1
  have hUR : ∀ m, (productsLe Kf (coord Qd) m).map (LinearMap.mulLeft Kf (pi h Δ)) ≤
      S.sup fun b => (productsLe Kf z (m + c)).map (LinearMap.mulLeft Kf ((pi h ∘ id) b)) := by
    intro m
    rintro _ ⟨x, hx, rfl⟩
    have hsp := productsLe_le_span (K := Kf) (R := Bq) (R' := Rd) (pi h) (coord I) m
    rw [pi_coord] at hsp
    have hx' := hsp hx
    have htrans : (S.sup fun b => (productsLe k τ (m + c)).map (LinearMap.mulLeft k b)) ≤
        ((S.sup fun b => (productsLe Kf z (m + c)).map
          (LinearMap.mulLeft Kf ((pi h ∘ id) b))).restrictScalars k).comap (pi h).toLinearMap := by
      refine Finset.sup_le fun b hb' => ?_
      rintro _ ⟨t, ht, rfl⟩
      rw [Submodule.mem_comap, LinearMap.mulLeft_apply, AlgHom.toLinearMap_apply, map_mul,
        Submodule.restrictScalars_mem]
      exact Finset.le_sup (f := fun b => (productsLe Kf z (m + c)).map
        (LinearMap.mulLeft Kf ((pi h ∘ id) b))) hb' ⟨pi h t, htr _ t ht, rfl⟩
    have hle : Submodule.span Kf (pi h '' productsLe k (coord I) m) ≤
        (S.sup fun b => (productsLe Kf z (m + c)).map
          (LinearMap.mulLeft Kf ((pi h ∘ id) b))).comap (LinearMap.mulLeft Kf (pi h Δ)) := by
      rw [Submodule.span_le]
      rintro _ ⟨y, hy, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_comap, LinearMap.mulLeft_apply, ← map_mul]
      exact htrans (hU m ⟨y, hy, rfl⟩)
    exact hle hx'
  obtain ⟨h1, h2⟩ := rank_deg hQ z hz S (pi h ∘ id) hbR hind hδ hUR hS
  refine ⟨?_, h2⟩
  rw [h1, Nat.card_eq_fintype_card, Fintype.card_fin]

end PerD

end Generic

end

end A173
