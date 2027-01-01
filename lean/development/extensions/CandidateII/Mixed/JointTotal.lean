import CandidateII.Mixed.ConstLevels
import CandidateII.Mixed.JointTools
import Core.Return169

/-!
# Density of subgroups of the product group and the translated joint tuple

`joint_raw_dense`: Lemma `norm:wittsub` for the product of the variable group `II169.GW` of a
column layout and the constant group. `joint_total`: a polynomial over `Ω` that vanishes on the
translates of the joint tuple by a subgroup dense at level zero is zero.
-/

set_option autoImplicit false

noncomputable section
namespace CandidateII.Mixed

open II105 II106 II108 II150 II151 II153 II155 II156 II161 II164 II166 II154 II159 II162 II157
open II168 II169 Finset MvPolynomial
open scoped Classical

/-- Vanishing on translates, when the translates are polynomial in raw coordinates that are dense
and the polynomial map is onto. -/
theorem total_of {Γ Key Key' Ω E : Type} [Field Ω] [Infinite Ω] [Field E] (ι : Ω →+* E) (H : Set Γ)
    (R : Γ → Key' → Ω)
    (raw : ∀ P : MvPolynomial Key' Ω, (∀ x ∈ H, eval (R x) P = 0) → P = 0)
    (W : Key → MvPolynomial Key' E) (Z : Γ → Key → E)
    (hZ : ∀ x ∈ H, ∀ k, eval (ι ∘ R x) (W k) = Z x k)
    (onto : ∀ z : Key → Ω, ∃ y : Key' → E, ∀ k, eval y (W k) = ι (z k))
    (P : MvPolynomial Key Ω) (h : ∀ x ∈ H, eval₂Hom ι (Z x) P = 0) : P = 0 := by
  let T : MvPolynomial Key' E := eval₂Hom (MvPolynomial.C.comp ι) W P
  have evT : ∀ y : Key' → E, eval y T = eval₂Hom ι (fun k => eval y (W k)) P := by
    intro y
    unfold T
    rw [map_eval₂Hom]
    congr 2
    ext c
    simp
  have T0 : T = 0 := by
    refine dense_change ι (S := R '' H) ?_ T ?_
    · exact fun Q hQ => raw Q fun x hx => hQ _ ⟨x, hx, rfl⟩
    · rintro _ ⟨x, hx, rfl⟩
      rw [evT, ← h x hx]
      congr 2
      funext k
      exact hZ x hx k
  apply MvPolynomial.funext
  intro z
  obtain ⟨y, hy⟩ := onto z
  have h1 := evT y
  simp only [hy] at h1
  rw [T0, map_zero] at h1
  apply ι.injective
  rw [map_zero, map_zero]
  have h2 := MvPolynomial.eval₂_comp_left ι (RingHom.id Ω) z P
  rw [RingHom.comp_id] at h2
  exact h2.trans h1.symm

variable {K L : Type} [Field K] [NormedField L]
    {l : ℕ} [hp : Fact l.Prime] [NormedAlgebra ℚ_[l] L]
    {j : K →+* L} {I : Type} {G : I → Type}
variable {𝕜 : Type} [Field 𝕜] [IsAlgClosed 𝕜] [CharP 𝕜 l] [CharP (O 𝕜) l] {M' : Type} {r' : ℕ}

omit [IsAlgClosed 𝕜] [CharP 𝕜 l] [CharP (O 𝕜) l] in
theorem first_eq (s : Columns l j G) (pos : ∀ i, 0 < s.len i) (x : GW s (O 𝕜)) (i : Fin s.count) :
    II169.first s x i = TruncatedWittVector.coeff ⟨0, pos i⟩ (x i) := by
  change (vec s (dec s x) i).coeff 0 = _
  rw [vec, WittVector.coeff_mk, dite_eq_left (pos i)]
  exact congrArg (II107.coord x) (s.index.apply_symm_apply ⟨i, ⟨0, pos i⟩⟩)

omit [IsAlgClosed 𝕜] [CharP 𝕜 l] in
/-- Lemma `norm:wittsub` for the product group. -/
theorem joint_raw_dense (s : Columns l j G) (pos : ∀ i, 0 < s.len i)
    (H : AddSubgroup (GW s (O 𝕜) × CG l 𝕜 M' r'))
    (hH : ∀ P : MvPolynomial (Fin s.count ⊕ (M' × Fin r')) (O 𝕜),
      (∀ x ∈ H, eval (Sum.elim (II169.first s x.1) (cproj x.2)) P = 0) → P = 0)
    (P : MvPolynomial (Fin s.dim ⊕ CKey M' r') (O 𝕜))
    (h : ∀ x ∈ H, eval (Sum.elim (dec s x.1) (ofG x.2)) P = 0) : P = 0 := by
  let K1 : Finset (M' × Fin r') := P.vars.toRight.image Prod.fst
  let N := P.vars.toRight.sup Prod.snd + 1
  let n : Fin s.count ⊕ K1 → ℕ := Sum.elim s.len fun _ => N
  have npos : ∀ i, 0 < n i := by
    rintro (i | i)
    · exact pos i
    · exact Nat.succ_pos _
  let e1 : (Σ i, Fin (n i)) → Fin s.dim ⊕ CKey M' r' := fun z => match z with
    | ⟨Sum.inl i, b⟩ => Sum.inl (s.index.symm ⟨i, b⟩)
    | ⟨Sum.inr i, b⟩ => Sum.inr (i.val, b.val)
  have e1inj : Function.Injective e1 := by
    rintro ⟨i | i, b⟩ ⟨i' | i', b'⟩ hh
    · have h1 := s.index.symm.injective (Sum.inl.inj hh)
      cases h1
      rfl
    · exact absurd hh Sum.inl_ne_inr
    · exact absurd hh Sum.inr_ne_inl
    · have h1 := Sum.inr.inj hh
      have h2 : i = i' := Subtype.ext (congrArg Prod.fst h1)
      subst h2
      have h3 : b = b' := Fin.ext (congrArg Prod.snd h1)
      rw [h3]
  obtain ⟨Q, hPQ⟩ := exists_rename_eq_of_vars_subset_range P e1 e1inj (by
    rintro (k | ⟨i, b⟩) hv
    · exact ⟨⟨Sum.inl (s.index k).1, (s.index k).2⟩, congrArg Sum.inl (s.index.symm_apply_apply k)⟩
    · have hv' := mem_toRight.mpr hv
      exact ⟨⟨Sum.inr ⟨i, mem_image.mpr ⟨(i, b), hv', rfl⟩⟩,
        ⟨b, Nat.lt_succ_of_le (Finset.le_sup (f := Prod.snd) hv')⟩⟩, rfl⟩)
  rw [← hPQ] at h ⊢
  let Φ : GW s (O 𝕜) × CG l 𝕜 M' r' →+ ∀ i, TruncatedWittVector l (n i) (O 𝕜) :=
    AddMonoidHom.mk' (fun x i => match i with
      | Sum.inl i => x.1 i
      | Sum.inr i => WittVector.truncate N (x.2 i.val)) (by
        intro x y
        funext i
        rcases i with i | i
        · rfl
        · exact map_add (WittVector.truncate N) _ _)
  have hQ : Q = 0 := by
    refine witt_dense n npos (H.map Φ) ?_ Q ?_
    · intro R hR
      apply rename_injective (Sum.map id Subtype.val : Fin s.count ⊕ K1 → Fin s.count ⊕ (M' × Fin r'))
        (Function.injective_id.sumMap Subtype.val_injective)
      rw [map_zero]
      apply hH
      intro x hx
      rw [eval_rename, ← hR (Φ x) ⟨x, hx, rfl⟩]
      congr 2
      funext i
      rcases i with i | i
      · exact first_eq s pos x.1 i
      · exact (WittVector.coeff_truncate (p := l) (x.2 i.val) ⟨0, Nat.succ_pos _⟩).symm
    · rintro _ ⟨x, hx, rfl⟩
      rw [← h x hx, eval_rename]
      congr 2
      funext z
      rcases z with ⟨i | i, b⟩
      · change _ = II107.coord x.1 (s.index (s.index.symm ⟨i, b⟩))
        rw [Equiv.apply_symm_apply]
        rfl
      · exact WittVector.coeff_truncate (p := l) (x.2 i.val) b
  rw [hQ, map_zero]

section Grid
variable [CharZero K] {q m M J : ℕ} {N : I → Set (K × K)} [Algebra (ZMod l) 𝕜]
    {t : Data l q I G} {u : Fin m → Index q G N}
variable {T : Tags N G} {d : Pair l j T J}
variable (g : Grid t j u M J) (a : Model t d) (gp : g.par = a.par) {w : Setup 𝕜 q}

omit [IsAlgClosed 𝕜] [CharP 𝕜 l] [CharP (O 𝕜) l] in
theorem changeV_map {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) (D : ℕ → Mat d A)
    (y : Key g → A) (k : Key g) :
    φ (changeV g a gp D y k) = changeV g a gp (fun n => (D n).map φ) (φ ∘ y) k := by
  simp only [changeV, map_sum, map_mul, Matrix.map_apply, Function.comp_apply]

theorem blend_eval {Ω E B' : Type} [Field Ω] [Field E] (ι : Ω →+* E) (B : ℕ → Mat d Ω)
    (p : Key g → E) (y : Fin g.columns.dim ⊕ B' → E) (k : Key g) :
    eval y (changeV g a gp (fun n => (B n).map ((MvPolynomial.C : E →+* MvPolynomial _ E).comp ι))
      (plus g.columns ((MvPolynomial.C : E →+* MvPolynomial _ E) ∘ p)
        (fun i => MvPolynomial.X (Sum.inl i))) k) =
      changeV g a gp (fun n => (B n).map ι) (plus g.columns p (y ∘ Sum.inl)) k := by
  rw [changeV_map]
  have e1 : (fun n => ((B n).map ((MvPolynomial.C : E →+* MvPolynomial _ E).comp ι)).map (eval y)) =
      fun n => (B n).map ι := by
    funext n
    ext i v
    simp
  have e2 : eval y ∘ plus g.columns ((MvPolynomial.C : E →+* MvPolynomial _ E) ∘ p)
      (fun i => MvPolynomial.X (Sum.inl i)) = plus g.columns p (y ∘ Sum.inl) := by
    funext i
    rw [Function.comp_apply, II151.plusMap]
    congr 1
    · funext i
      simp
    · funext i
      simp
  rw [e1, e2]

set_option maxHeartbeats 800000 in
omit [IsAlgClosed 𝕜] [CharP 𝕜 l] in
/-- Property "total" of the translated joint tuple. -/
theorem joint_total (f : II169.Frame d w) (X : M' × Fin r' → WittVector l (E 𝕜))
    (H : AddSubgroup (GW g.columns (O 𝕜) × CG l 𝕜 M' r'))
    (hH : ∀ P : MvPolynomial (Fin g.columns.count ⊕ (M' × Fin r')) (O 𝕜),
      (∀ x ∈ H, eval (Sum.elim (II169.first g.columns x.1) (cproj x.2)) P = 0) → P = 0)
    (P : MvPolynomial (II150.Scalar g.columns ⊕ CKey M' r') (O 𝕜))
    (h : ∀ x ∈ H, eval₂Hom (inc 𝕜)
      (Sum.elim (fun k : II150.Scalar g.columns => II169.Z g a gp f x.1 k.val) (Zc X x.2)) P = 0) :
    P = 0 := by
  let ι := inc 𝕜
  let A := MvPolynomial (Fin g.columns.dim ⊕ CKey M' r') (E 𝕜)
  let cA : E 𝕜 →+* A := MvPolynomial.C
  let W : II150.Scalar g.columns ⊕ CKey M' r' → A := Sum.elim
    (fun k => changeV g a gp (fun n => (f.B n).map (cA.comp ι))
      (plus g.columns (cA ∘ point g.columns w.world) (fun i => MvPolynomial.X (Sum.inl i))) k.val)
    (fun k => rename Sum.inr (univX X k))
  have W1 : ∀ (y : Fin g.columns.dim ⊕ CKey M' r' → E 𝕜) (k : II150.Scalar g.columns),
      eval y (W (Sum.inl k)) = changeV g a gp (fun n => (f.B n).map ι)
        (plus g.columns (point g.columns w.world) (y ∘ Sum.inl)) k.val :=
    fun y k => blend_eval g a gp ι f.B (point g.columns w.world) y k.val
  have W2 : ∀ (y : Fin g.columns.dim ⊕ CKey M' r' → E 𝕜) (k : CKey M' r'),
      eval y (W (Sum.inr k)) = eval (y ∘ Sum.inr) (univX X k) := by
    intro y k
    change eval y (rename Sum.inr (univX X k)) = _
    rw [eval_rename]
  refine total_of ι (H : Set _) (fun x : GW g.columns (O 𝕜) × CG l 𝕜 M' r' =>
      Sum.elim (dec g.columns x.1) (ofG x.2))
    (joint_raw_dense g.columns (fun i => (g.layout i).2.1) H hH) W
    (fun x : GW g.columns (O 𝕜) × CG l 𝕜 M' r' =>
      Sum.elim (fun k : II150.Scalar g.columns => II169.Z g a gp f x.1 k.val) (Zc X x.2))
    ?_ ?_ P h
  · rintro x - (k | k)
    · rw [W1]
      rfl
    · rw [W2, univX_eval, Sum.elim_inr, Zc]
      congr 2
  · intro z
    let y0 : Key g → E 𝕜 := fun k => if hk : g.columns.order (g.columns.index k).1 = 0 then
      ι (z (Sum.inl ⟨k, hk⟩)) else 0
    let D (n) := (f.D n).map ι
    obtain ⟨v, hv⟩ := plusOnto g.columns (point g.columns w.world) (changeV g a gp D y0)
    have inv (n) : (f.B n).map ι * D n = 1 := by
      have hh := congrArg ι.mapMatrix (f.inv n)
      rw [map_mul, map_one] at hh
      exact hh
    let zW : M' × Fin r' → WittVector l (E 𝕜) := fun i =>
      WittVector.mk l fun n => ι (z (Sum.inr (i, n)))
    refine ⟨Sum.elim v (fun k => (zW k.1 - X k.1).coeff k.2), ?_⟩
    rintro (k | k)
    · rw [W1, Sum.elim_comp_inl, hv, II169.inverse g a gp _ _ inv]
      exact dite_eq_left k.property
    · rw [W2, Sum.elim_comp_inr, univX_eval,
        show (WittVector.mk l fun n => (zW k.1 - X k.1).coeff n) = zW k.1 - X k.1 from rfl,
        add_sub_cancel]
      exact congrFun (WittVector.coeff_mk _ _) _

end Grid

end CandidateII.Mixed
