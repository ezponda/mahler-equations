import CandidateI.Thin.CompPkData
import CandidateI.Thin.CompSeries

/-!
# Proposition `thinrank` for the printed tails

Article I-R9, Proposition `thinrank` (`paper/thin.tex`), with the objects of the printed proof:
tails `y° = (y_σ)_{σ < s}` (`s = t − r`) and `f° = (f_ρ)_{ρ < r}`, rotations `ζ_0, …, ζ_{k'}`
(`k = k' + 1`), `F_{i,ρ} = f_ρ(ζ_i z)`, operators `(i, μ)`, `|μ| ≤ d`, acting by `F_i^μ`
(`Fop`), `𝓔`, `𝒩 = A`, clean indices `Cl`, `L = (k+1)d`, `𝒫 = (𝓔 + 𝒯_L) ∩ [0,R)` (`pfSet`).

`V_l` is taken as the span of `z^j (y°)^ν F_{o_1} ⋯ F_{o_m}` with `m ≤ l` operators. This is
contained in the printed `V_l` (`Σ_i |μ_i| ≤ ld`) and has the same `V_0`; the proof of
Lemma `thincomp` uses only `F_o V_l ⊂ V_{l+1}`, the supports and `V_0`, so the bound on `R_d` is
the same. `R_d` is the dimension of the span of the observations of the columns
`z^j (y°)^ν (f°)^μ`.

Hypotheses kept (all explicit): the pairwise conclusion of `phases_packets_fam` (`hpw`); the
supports of the tails below `R` on `A` and, for `y°` and `F_i − F_1`, on `Cl`; `A ≥ D`;
`q ∣ n` on the support of `y°` and `ζ_i^q = 1`; the range; the order bound (`hord0`, `hord`).
-/

set_option autoImplicit false

namespace CandidateI.Thin.Comp

open Module PowerSeries

variable {K : Type*} [Field K]

theorem suppOn_mprod {β : Type*} {R : ℕ} {A : Set ℕ} (g : β → K⟦X⟧)
    (hg : ∀ b, SuppOn R A (g b)) (m : Multiset β) :
    SuppOn R (Sums A (Multiset.card m)) ((m.map g).prod) := by
  induction m using Multiset.induction_on with
  | empty => simpa using suppOn_one (K := K) R A 0
  | cons b m ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons]
    refine suppOn_mono ?_ (suppOn_mul (hg b) ih)
    rintro _ ⟨x, hx, y, hy, rfl⟩
    rw [add_comm (Multiset.card m)]
    exact sums_add (sums_one hx) hy

theorem sums_list {A : Set ℕ} {d : ℕ} :
    ∀ l : List ℕ, (∀ x ∈ l, x ∈ Sums A d) → l.sum ∈ Sums A (l.length * d)
  | [], _ => by simpa using sums_zero A 0
  | a :: l, h => by
    rw [List.sum_cons, List.length_cons, Nat.add_mul, one_mul, add_comm (l.length * d)]
    exact sums_add (h a (by simp)) (sums_list l fun x hx => h x (by simp [hx]))

theorem sums_flatten {A : Set ℕ} {d m n : ℕ} (h : n ∈ Sums (Sums A d) m) :
    n ∈ Sums A (m * d) := by
  obtain ⟨l, hl, hlA, rfl⟩ := h
  exact sums_mono_len (Nat.mul_le_mul_right d hl) (sums_list l hlA)

/-- `(y°)^ν` for `ν ∈ Sym (Option (Fin s)) d`. -/
noncomputable def ynu {s d : ℕ} (y : Fin s → K⟦X⟧) (ν : Sym (Option (Fin s)) d) : K⟦X⟧ :=
  (((ν : Multiset (Option (Fin s))).filterMap id).map y).prod

theorem suppOn_ynu {s d R : ℕ} {A : Set ℕ} (y : Fin s → K⟦X⟧) (hy : ∀ σ, SuppOn R A (y σ))
    (ν : Sym (Option (Fin s)) d) : SuppOn R (Sums A d) (ynu y ν) :=
  suppOn_mono (sums_mono_len ((card_filterMap_le _ _).trans_eq ν.2)) (suppOn_mprod y hy _)

theorem rescale_ynu {s d : ℕ} (y : Fin s → K⟦X⟧) {ζ : K} {q : ℕ} (hζ : ζ ^ q = 1)
    (hyq : ∀ σ n, PowerSeries.coeff n (y σ) ≠ 0 → q ∣ n) (ν : Sym (Option (Fin s)) d) :
    rescale ζ (ynu y ν) = ynu y ν := by
  unfold ynu
  rw [map_multiset_prod, Multiset.map_map]
  congr 1
  refine Multiset.map_congr rfl fun σ _ => ?_
  exact rescale_eq_self hζ (hyq σ)

/-- `(f°)^μ`. -/
noncomputable def fmu {r d : ℕ} (fo : Fin r → K⟦X⟧) (μ : Expo r d) : K⟦X⟧ :=
  ∏ ρ, fo ρ ^ (μ.1 ρ : ℕ)

theorem suppOn_fmu {r d R : ℕ} {A : Set ℕ} (fo : Fin r → K⟦X⟧) (hf : ∀ ρ, SuppOn R A (fo ρ))
    (μ : Expo r d) : SuppOn R (Sums A d) (fmu fo μ) :=
  suppOn_mono (sums_mono_len μ.2) (suppOn_prod Finset.univ fo hf fun ρ => (μ.1 ρ : ℕ))

theorem Fop_eq_rescale {k r d : ℕ} (fo : Fin r → K⟦X⟧) (ζ : Fin k → K) (o : Fin k × Expo r d) :
    Fop (fun i ρ => rescale (ζ i) (fo ρ)) o = rescale (ζ o.1) (fmu fo o.2) := by
  unfold Fop fmu
  rw [map_prod]
  simp only [map_pow]

/-- `V_l`: products of `z^j (y°)^ν` with at most `l` operators. -/
noncomputable def Vlev {s r k d : ℕ} (Ef : Finset ℕ) (y : Fin s → K⟦X⟧)
    (F : Fin k → Fin r → K⟦X⟧) (l : ℕ) : Submodule K K⟦X⟧ :=
  Submodule.span K {x | ∃ j ∈ Ef, ∃ ν : Sym (Option (Fin s)) d, ∃ w : List (Fin k × Expo r d),
    w.length ≤ l ∧ x = X ^ j * ynu y ν * (w.map (Fop F)).prod}

theorem Vlev_mul {s r k d : ℕ} (Ef : Finset ℕ) (y : Fin s → K⟦X⟧) (F : Fin k → Fin r → K⟦X⟧)
    (o : Fin k × Expo r d) (l : ℕ) {A : K⟦X⟧} (hA : A ∈ Vlev (d := d) Ef y F l) :
    Fop F o * A ∈ Vlev (d := d) Ef y F (l + 1) := by
  induction hA using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j, hj, ν, w, hw, rfl⟩ := hx
    refine Submodule.subset_span ⟨j, hj, ν, o :: w, by simp; omega, ?_⟩
    rw [List.map_cons, List.prod_cons]
    ring
  | zero =>
    rw [mul_zero]
    exact Submodule.zero_mem _
  | add x z _ _ hx hz =>
    rw [mul_add]
    exact Submodule.add_mem _ hx hz
  | smul c x _ hx =>
    rw [mul_smul_comm]
    exact Submodule.smul_mem _ c hx

theorem Vlev_supp {s r k d R : ℕ} {A : Set ℕ} (Ef : Finset ℕ) (y : Fin s → K⟦X⟧)
    (F : Fin k → Fin r → K⟦X⟧) (hy : ∀ σ, SuppOn R A (y σ)) (hF : ∀ i ρ, SuppOn R A (F i ρ))
    (l : ℕ) {B : K⟦X⟧} (hB : B ∈ Vlev (d := d) Ef y F l) :
    SuppOn R {m | ∃ j ∈ Ef, ∃ n ∈ Sums A ((l + 1) * d), m = j + n} B := by
  rw [← mem_suppSub]
  refine (Submodule.span_le.mpr ?_) hB
  rintro _ ⟨j, hj, ν, w, hw, rfl⟩
  have hFo : ∀ o : Fin k × Expo r d, SuppOn R (Sums A d) (Fop F o) := fun o =>
    suppOn_mono (sums_mono_len o.2.2) (suppOn_prod Finset.univ (F o.1) (hF o.1) _)
  have hw' : SuppOn R (Sums (Sums A d) w.length) ((w.map (Fop F)).prod) := by
    have := suppOn_mprod (Fop F) hFo (w : Multiset (Fin k × Expo r d))
    simpa using this
  have h1 := suppOn_mul (suppOn_mul (suppOn_X_pow (K := K) R j) (suppOn_ynu y hy ν)) hw'
  refine suppOn_mono ?_ h1
  rintro _ ⟨_, ⟨j', hj', n1, hn1, rfl⟩, n2, hn2, rfl⟩
  have hjj : j' = j := hj'
  refine ⟨j', hjj ▸ hj, n1 + n2, ?_, by ring⟩
  have hn2' : n2 ∈ Sums A (w.length * d) := sums_flatten hn2
  have := sums_add hn1 hn2'
  refine sums_mono_len ?_ this
  have := Nat.mul_le_mul_right d hw
  rw [Nat.add_mul, one_mul]
  omega

end CandidateI.Thin.Comp
