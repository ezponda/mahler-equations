import CandidateI.Thin.CompOrder
import CandidateI.Thin.CompPrinted

/-!
# The order bound for the tails of the tuple (`thintuple`)

Article I-R9, proof of Lemma `thincomp`(iii) (`paper/thin.tex`). The tuple of the text is
`𝐲, 𝐟(ζ_i z) − 𝐟(z)` (`2 ≤ i ≤ k`), here `gT y f ζ` on `Fin s ⊕ (Fin k' × Fin r)` with `k = k' + 1`
(`ζ_1` is `ζ ⟨0, _⟩`). Its prefixes are `gT τy τf ζ`, so its tails are `𝐲° = 𝐲 − τ_𝐲` and
`F_{i+1} − F_1` with `F_i = 𝐟°(ζ_i z)`, `𝐟° = 𝐟 − τ_𝐟`.

`order_tails`: from `TupleInput S (gT y f ζ)` (the input of Theorem `fixedorder`) there is
`C_{2d}` such that, for all prefixes with common denominator `D` (`D(0) ≠ 0`, degrees `≤ m`),
every nontrivial combination of the series of the hypotheses `hord0`, `hord` of
`thinrank_printed` (for any `ℰ ⊂ [0, Hn]`) has a nonzero coefficient of index
`≤ C_{2d} (Hn + 2dm + 1)`. The polynomial attached to the combination is `polyP` of `CompOrder`
for the data `j`, `u = ν' ⊕ λ'` (the variables of `𝐲°` and of the differences), whose
`z`-degree is `≤ Hn` and whose degree in the other variables is `≤ 2d`.
-/

set_option autoImplicit false

namespace CandidateI.Thin.Comp

open ArticleI PowerSeries

noncomputable section

/-! ### Multisets over `Option` -/

theorem card_eq_filterMap_add_count {α : Type*} [DecidableEq α] (s : Multiset (Option α)) :
    Multiset.card s = Multiset.card (s.filterMap id) + s.count none := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    cases a with
    | none =>
      rw [Multiset.filterMap_cons_none (f := id) none s rfl, Multiset.card_cons,
        Multiset.count_cons_self, ih]
      omega
    | some b =>
      rw [Multiset.filterMap_cons_some id (some b) s rfl, Multiset.card_cons, Multiset.card_cons,
        Multiset.count_cons_of_ne (Option.some_ne_none b).symm, ih]
      omega

theorem count_some_filterMap {α : Type*} [DecidableEq α] (s : Multiset (Option α)) (x : α) :
    (s.filterMap id).count x = s.count (some x) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    cases a with
    | none =>
      rw [Multiset.filterMap_cons_none (f := id) none s rfl, ih,
        Multiset.count_cons_of_ne (Option.some_ne_none x)]
    | some b =>
      rw [Multiset.filterMap_cons_some id (some b) s rfl, Multiset.count_cons, Multiset.count_cons,
        ih]
      simp

theorem sym_eq_of_filterMap {α : Type*} {d : ℕ} {ν ν' : Sym (Option α) d}
    (h : (ν : Multiset (Option α)).filterMap id = (ν' : Multiset (Option α)).filterMap id) :
    ν = ν' := by
  classical
  refine Sym.coe_injective (Multiset.ext' fun a => ?_)
  cases a with
  | none =>
    have h1 := card_eq_filterMap_add_count (ν : Multiset (Option α))
    have h2 := card_eq_filterMap_add_count (ν' : Multiset (Option α))
    rw [Sym.card_coe] at h1 h2
    rw [h] at h1
    omega
  | some x => rw [← count_some_filterMap, ← count_some_filterMap, h]

theorem count_inl_add {α β : Type*} [DecidableEq α] [DecidableEq β] (A : Multiset α)
    (B : Multiset β) (x : α) :
    (A.map Sum.inl + B.map Sum.inr).count (Sum.inl x) = A.count x := by
  have h0 : (B.map Sum.inr).count (Sum.inl x : α ⊕ β) = 0 :=
    Multiset.count_eq_zero_of_notMem fun hm => by
      obtain ⟨b, -, hb⟩ := Multiset.mem_map.mp hm
      exact Sum.inr_ne_inl hb
  rw [Multiset.count_add, Multiset.count_map_eq_count' _ _ Sum.inl_injective, h0, add_zero]

theorem count_inr_add {α β : Type*} [DecidableEq α] [DecidableEq β] (A : Multiset α)
    (B : Multiset β) (x : β) :
    (A.map Sum.inl + B.map Sum.inr).count (Sum.inr x) = B.count x := by
  have h0 : (A.map Sum.inl).count (Sum.inr x : α ⊕ β) = 0 :=
    Multiset.count_eq_zero_of_notMem fun hm => by
      obtain ⟨b, -, hb⟩ := Multiset.mem_map.mp hm
      exact Sum.inl_ne_inr hb
  rw [Multiset.count_add, Multiset.count_map_eq_count' _ _ Sum.inr_injective, h0, zero_add]

/-! ### The tuple and its data -/

/-- The tuple (`thintuple`): `𝐲`, then `𝐟(ζ_{i+1} z) − 𝐟(ζ_1 z)` for `i < k'`. -/
def gT {s r k' : ℕ} (y : Fin s → Series) (f : Fin r → Series) (ζ : Fin (k' + 1) → K) :
    Fin s ⊕ (Fin k' × Fin r) → Series :=
  Sum.elim y fun p => rescale (ζ p.1.succ) (f p.2) - rescale (ζ ⟨0, Nat.succ_pos k'⟩) (f p.2)

/-- The variables of `z^j (𝐲°)^ν D_λ`: `ν'` on the left, `λ'` on the right. -/
def uData {s r k' d : ℕ} (ν : Sym (Option (Fin s)) d) (lm : Sym (Option (Fin k' × Fin r)) d) :
    Multiset (Fin s ⊕ (Fin k' × Fin r)) :=
  ((ν : Multiset (Option (Fin s))).filterMap id).map Sum.inl +
    ((lm : Multiset (Option (Fin k' × Fin r))).filterMap id).map Sum.inr

theorem uData_inj {s r k' d : ℕ} {ν ν' : Sym (Option (Fin s)) d}
    {lm lm' : Sym (Option (Fin k' × Fin r)) d} (h : uData ν lm = uData ν' lm') :
    ν = ν' ∧ lm = lm' := by
  classical
  refine ⟨sym_eq_of_filterMap (Multiset.ext' fun x => ?_),
    sym_eq_of_filterMap (Multiset.ext' fun x => ?_)⟩
  · rw [← count_inl_add _ (((lm : Multiset (Option (Fin k' × Fin r))).filterMap id)) x,
      ← count_inl_add _ (((lm' : Multiset (Option (Fin k' × Fin r))).filterMap id)) x]
    exact congrArg (Multiset.count (Sum.inl x)) h
  · rw [← count_inr_add (((ν : Multiset (Option (Fin s))).filterMap id)) _ x,
      ← count_inr_add (((ν' : Multiset (Option (Fin s))).filterMap id)) _ x]
    exact congrArg (Multiset.count (Sum.inr x)) h

theorem card_uData {s r k' d : ℕ} (ν : Sym (Option (Fin s)) d)
    (lm : Sym (Option (Fin k' × Fin r)) d) : Multiset.card (uData ν lm) ≤ 2 * d := by
  have h1 := card_filterMap_le (id : Option (Fin s) → Option (Fin s)) ν
  have h2 := card_filterMap_le (id : Option (Fin k' × Fin r) → Option (Fin k' × Fin r)) lm
  rw [Sym.card_coe] at h1 h2
  simp only [uData, Multiset.card_add, Multiset.card_map]
  omega

theorem prod_uData {s r k' d : ℕ} (y τy : Fin s → Series) (f τf : Fin r → Series)
    (ζ : Fin (k' + 1) → K) (ν : Sym (Option (Fin s)) d) (lm : Sym (Option (Fin k' × Fin r)) d) :
    ((uData ν lm).map fun i => gT y f ζ i - gT τy τf ζ i).prod =
      ynu (fun σ => y σ - τy σ) ν * Dlam (fun i ρ => rescale (ζ i) (f ρ - τf ρ)) lm := by
  simp only [uData, Multiset.map_add, Multiset.prod_add, Multiset.map_map, ynu, Dlam, diffSet]
  congr 2
  refine Multiset.map_congr rfl fun p _ => ?_
  simp only [Function.comp_apply, gT, Sum.elim_inr, map_sub]
  abel

/-- **The order bound for the tails.** -/
theorem order_tails {S : Alphabet} (hs : PrimeSet S) {s r k' : ℕ} (y : Fin s → Series)
    (f : Fin r → Series) (ζ : Fin (k' + 1) → K) (hg : TupleInput S (gT y f ζ)) (d : ℕ) :
    ∃ Cd : ℕ, ∀ (τy : Fin s → Series) (τf : Fin r → Series) (D : Polynomial K)
      (N : Fin s ⊕ (Fin k' × Fin r) → Polynomial K) (m : ℕ),
      D.eval 0 ≠ 0 → D.natDegree ≤ m → (∀ i, (N i).natDegree ≤ m) →
      (∀ i, (D : Series) * gT τy τf ζ i = (N i : Series)) →
      ∀ (Hn : ℕ) (Ef : Finset ℕ), (∀ j ∈ Ef, j ≤ Hn) →
        (∀ cf : ↥Ef × Sym (Option (Fin s)) d → K, cf ≠ 0 →
          ∃ w ≤ Cd * (Hn + m * (2 * d) + 1), PowerSeries.coeff w
            (∑ a, cf a • (X ^ (a.1 : ℕ) * ynu (fun σ => y σ - τy σ) a.2)) ≠ 0) ∧
        (∀ cf : (↥Ef × Sym (Option (Fin s)) d) × Sym (Option (Fin k' × Fin r)) d → K, cf ≠ 0 →
          ∃ w ≤ Cd * (Hn + m * (2 * d) + 1), PowerSeries.coeff w
            (∑ x, cf x • ((X ^ (x.1.1 : ℕ) * ynu (fun σ => y σ - τy σ) x.1.2) *
              Dlam (fun i ρ => rescale (ζ i) (f ρ - τf ρ)) x.2)) ≠ 0) := by
  obtain ⟨Cd, hC⟩ := order_of_data hs hg (2 * d)
  refine ⟨Cd, fun τy τf D N m hd0 hdm hn frac Hn Ef hEf => ⟨fun cf hcf => ?_, fun cf hcf => ?_⟩⟩
  · -- the columns `z^j (𝐲°)^ν`: data `(j, ν')`, `λ = 0`
    let lm0 : Sym (Option (Fin k' × Fin r)) d := Sym.replicate d none
    obtain ⟨w, hw, hcw⟩ := hC (gT τy τf ζ) D N m hd0 hdm hn frac Hn (↥Ef × Sym (Option (Fin s)) d)
      (fun a => (a.1 : ℕ)) (fun a => uData a.2 lm0)
      (fun a b hab => by
        have h1 : (a.1 : ℕ) = b.1 := congrArg Prod.fst hab
        have h2 := (uData_inj (congrArg Prod.snd hab)).1
        exact Prod.ext (Subtype.ext h1) h2)
      (fun a => hEf _ a.1.2) (fun a => card_uData _ _) cf hcf
    refine ⟨w, hw, ?_⟩
    have hrep : ∀ n : ℕ,
        (Multiset.replicate n (none : Option (Fin k' × Fin r))).filterMap id = 0 := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Multiset.replicate_succ, Multiset.filterMap_cons_none (f := id) none _ rfl, ih]
    have hD : Dlam (fun i ρ => rescale (ζ i) (f ρ - τf ρ)) lm0 = 1 := by
      simp [Dlam, diffSet, lm0, Sym.replicate, hrep]
    convert hcw using 3 with a
    rw [prod_uData, hD, mul_one]
  · obtain ⟨w, hw, hcw⟩ := hC (gT τy τf ζ) D N m hd0 hdm hn frac Hn
      ((↥Ef × Sym (Option (Fin s)) d) × Sym (Option (Fin k' × Fin r)) d)
      (fun x => (x.1.1 : ℕ)) (fun x => uData x.1.2 x.2)
      (fun a b hab => by
        have h1 : (a.1.1 : ℕ) = b.1.1 := congrArg Prod.fst hab
        have h2 := uData_inj (congrArg Prod.snd hab)
        exact Prod.ext (Prod.ext (Subtype.ext h1) h2.1) h2.2)
      (fun x => hEf _ x.1.1.2) (fun x => card_uData _ _) cf hcf
    refine ⟨w, hw, ?_⟩
    convert hcw using 3 with x
    rw [prod_uData, mul_assoc]

end

end CandidateI.Thin.Comp
