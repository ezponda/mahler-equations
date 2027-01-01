import ArticleOne.BWeights
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Nat.Choose.Sum

/-!
# Corollary 16.10 (`valrotations`): the cells at one prime

`p` is a prime, `c = ν_p(L)`, `e = ν_p(M)`. The printed cells at `p` are the sets
`{ν_p(n) = i, n/p^i ≡ u mod p^e}` (`i < c`, `u` a unit) and `{p^c ∣ n, n/p^c ≡ u mod p^e}`.
Here `cell p c (p^e) n` is the pair (level, residue) of `n`, and `cells c (p^e)` the finite set of all
pairs. For `e = 0` the only residue is `0`, which is a unit modulo `1`.

* `card_cells`: there are `p^e + c φ(p^e)` cells.
* `gen_mem_span`: a local condition `p^i ∣ n, n/p^i ≡ ρ mod p^e` times `(ν_p(n) - i)^k` is a
  combination of indicators of cells and of powers `y^j`, `j ≤ k`, on the zero cell `(c, 0)`,
  with `y = ν_p(n) - c`.
* `loc_mem_span`: conversely the indicator of a cell, and `y^k` on the zero cell, are combinations of
  such local conditions with the same power `k`.
-/

set_option autoImplicit false

namespace CandidateI.Weights
noncomputable section
open Finset

/-- The cell of `n` at the prime `p`: its level `min(ν_p(n), c)` and the residue of
`n / p^level` modulo `q`. -/
def cell (p c q n : ℕ) : ℕ × ℕ :=
  (min (n.factorization p) c, n / p ^ min (n.factorization p) c % q)

/-- All cells: levels `i < c` with a unit residue, and level `c` with any residue. -/
def cells (c q : ℕ) : Finset (ℕ × ℕ) :=
  (range c ×ˢ (range q).filter fun u => q.Coprime u) ∪ ({c} ×ˢ range q)

theorem card_cells (c q : ℕ) : (cells c q).card = q + c * q.totient := by
  rw [cells, card_union_of_disjoint, card_product, card_product, card_range, card_singleton,
    card_range, one_mul, add_comm, Nat.totient_eq_card_coprime]
  rw [disjoint_left]
  rintro ⟨i, u⟩ h k
  have h1 := mem_range.1 (mem_product.1 h).1
  have h2 := mem_singleton.1 (mem_product.1 k).1
  exact absurd h2 h1.ne

variable {p : ℕ}

/-- Congruence modulo `p^r` determines `min(ν_p(n), r)`. -/
theorem min_val_congr (hp : p.Prime) {r n m : ℕ} (hn : n ≠ 0) (hm : m ≠ 0)
    (h : n ≡ m [MOD p ^ r]) : min (n.factorization p) r = min (m.factorization p) r := by
  have key : ∀ t, t ≤ r → (t ≤ n.factorization p ↔ t ≤ m.factorization p) := fun t ht => by
    rw [← hp.pow_dvd_iff_le_factorization hn, ← hp.pow_dvd_iff_le_factorization hm]
    exact (h.of_dvd (pow_dvd_pow p ht)).dvd_iff dvd_rfl
  have a := (key (min (n.factorization p) r) (min_le_right _ _)).1 (min_le_left _ _)
  have b := (key (min (m.factorization p) r) (min_le_right _ _)).2 (min_le_left _ _)
  omega

theorem pow_level_dvd (p c n : ℕ) : p ^ min (n.factorization p) c ∣ n :=
  (pow_dvd_pow p (min_le_left _ _)).trans (Nat.ordProj_dvd n p)

theorem div_congr (hp : p.Prime) {c e i n m : ℕ} (hi : i ≤ c) (dn : p ^ i ∣ n) (dm : p ^ i ∣ m)
    (h : n ≡ m [MOD p ^ (c + e)]) : n / p ^ i ≡ m / p ^ i [MOD p ^ e] := by
  obtain ⟨a, rfl⟩ := dn
  obtain ⟨b, rfl⟩ := dm
  have pos : 0 < p ^ i := pow_pos hp.pos _
  rw [Nat.mul_div_cancel_left _ pos, Nat.mul_div_cancel_left _ pos]
  have d : p ^ i * p ^ e ∣ p ^ (c + e) := by
    rw [← pow_add]
    exact pow_dvd_pow p (by omega)
  exact Nat.ModEq.mul_left_cancel' pos.ne' (h.of_dvd d)

/-- A cell is a union of residue classes modulo `p^(c+e)`. -/
theorem cell_congr (hp : p.Prime) {c e n m : ℕ} (hn : n ≠ 0) (hm : m ≠ 0)
    (h : n ≡ m [MOD p ^ (c + e)]) : cell p c (p ^ e) n = cell p c (p ^ e) m := by
  have lev : min (n.factorization p) c = min (m.factorization p) c := by
    have := min_val_congr hp hn hm h
    omega
  have dn := pow_level_dvd p c n
  unfold cell
  rw [lev] at dn ⊢
  exact Prod.ext rfl (div_congr hp (min_le_right _ _) dn (pow_level_dvd p c m) h)

theorem cell_mem (hp : p.Prime) {c e n : ℕ} (hn : n ≠ 0) :
    cell p c (p ^ e) n ∈ cells c (p ^ e) := by
  have pos : 0 < p ^ e := pow_pos hp.pos _
  unfold cell cells
  rw [mem_union, mem_product, mem_product]
  by_cases h : n.factorization p < c
  · left
    rw [min_eq_left h.le]
    refine ⟨mem_range.2 h, mem_filter.2 ⟨mem_range.2 (Nat.mod_lt _ pos), ?_⟩⟩
    have co : Nat.Coprime (n / p ^ n.factorization p) (p ^ e) :=
      ((Nat.coprime_ordCompl hp hn).pow_left e).symm
    have g := (Nat.mod_modEq (n / p ^ n.factorization p) (p ^ e)).gcd_eq
    exact Nat.Coprime.symm (g.trans co)
  · right
    rw [min_eq_right (not_lt.1 h)]
    exact ⟨mem_singleton_self _, mem_range.2 (Nat.mod_lt _ pos)⟩

/-- Every cell contains a positive integer. -/
theorem exists_cell (hp : p.Prime) {c e : ℕ} {κ : ℕ × ℕ} (h : κ ∈ cells c (p ^ e)) :
    ∃ t, t ≠ 0 ∧ cell p c (p ^ e) t = κ := by
  obtain ⟨i, u⟩ := κ
  have pos : 0 < p ^ e := pow_pos hp.pos _
  have ne : u + p ^ e ≠ 0 := by omega
  refine ⟨p ^ i * (u + p ^ e), (Nat.mul_pos (pow_pos hp.pos _) (by omega)).ne', ?_⟩
  have fac : (p ^ i * (u + p ^ e)).factorization p = i + (u + p ^ e).factorization p := by
    rw [Nat.factorization_mul (pow_pos hp.pos _).ne' ne, Finsupp.add_apply,
      Nat.factorization_pow_self hp]
  have data : min (i + (u + p ^ e).factorization p) c = i ∧ u < p ^ e := by
    rcases mem_union.1 h with h | h
    · obtain ⟨h1, h2⟩ := mem_product.1 h
      have hi : i < c := mem_range.1 h1
      obtain ⟨h3, h4⟩ := mem_filter.1 h2
      have hu : u < p ^ e := mem_range.1 h3
      have h4 : Nat.Coprime (p ^ e) u := h4
      have nd : ¬ p ∣ u + p ^ e := by
        intro d
        rcases Nat.eq_zero_or_pos e with rfl | he
        · rw [pow_zero] at hu d
          have : u = 0 := by omega
          subst this
          exact hp.one_lt.ne' (Nat.dvd_one.1 d)
        · have dq : p ∣ p ^ e := dvd_pow_self p he.ne'
          have du : p ∣ u := (Nat.dvd_add_left dq).1 d
          exact hp.one_lt.ne' (Nat.dvd_one.1 (h4 ▸ Nat.dvd_gcd dq du))
      rw [Nat.factorization_eq_zero_of_not_dvd nd]
      exact ⟨by omega, hu⟩
    · obtain ⟨h1, h2⟩ := mem_product.1 h
      have hi : i = c := mem_singleton.1 h1
      exact ⟨by omega, mem_range.1 h2⟩
  unfold cell
  rw [fac, data.1, Nat.mul_div_cancel_left _ (pow_pos hp.pos _), Nat.add_mod_right,
    Nat.mod_eq_of_lt data.2]

theorem fac_div_pow (hp : p.Prime) {c n : ℕ} (d : p ^ c ∣ n) :
    (n / p ^ c).factorization p = n.factorization p - c := by
  rw [Nat.factorization_div d, Finsupp.tsub_apply, Nat.factorization_pow_self hp]

theorem div_pow_ne_zero (hp : p.Prime) {c n : ℕ} (hn : n ≠ 0) (d : p ^ c ∣ n) :
    n / p ^ c ≠ 0 :=
  (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) d) (pow_pos hp.pos _)).ne'

/-- Outside the zero cell `(c, 0)` the exponent `ν_p(n)` depends only on the cell. -/
theorem val_of_cell (hp : p.Prime) {c e n m : ℕ} (hn : n ≠ 0) (hm : m ≠ 0)
    (h : cell p c (p ^ e) n = cell p c (p ^ e) m) (nz : cell p c (p ^ e) n ≠ (c, 0)) :
    n.factorization p = m.factorization p := by
  have lev : min (n.factorization p) c = min (m.factorization p) c := congrArg Prod.fst h
  by_cases l : n.factorization p < c
  · omega
  have l1 : c ≤ n.factorization p := not_lt.1 l
  have l2 : c ≤ m.factorization p := by omega
  have r : n / p ^ c % p ^ e = m / p ^ c % p ^ e := by
    have := congrArg Prod.snd h
    simpa only [cell, min_eq_right l1, min_eq_right l2] using this
  have r0 : n / p ^ c % p ^ e ≠ 0 := by
    intro z
    apply nz
    simp only [cell, min_eq_right l1, z]
  have dn : p ^ c ∣ n := (hp.pow_dvd_iff_le_factorization hn).2 l1
  have dm : p ^ c ∣ m := (hp.pow_dvd_iff_le_factorization hm).2 l2
  have eq := min_val_congr hp (r := e) (div_pow_ne_zero hp hn dn) (div_pow_ne_zero hp hm dm) r
  have small : (n / p ^ c).factorization p < e := by
    by_contra bad
    exact r0 (Nat.mod_eq_zero_of_dvd
      ((hp.pow_dvd_iff_le_factorization (div_pow_ne_zero hp hn dn)).2 (not_lt.1 bad)))
  rw [fac_div_pow hp dn] at small
  rw [fac_div_pow hp dn, fac_div_pow hp dm] at eq
  omega

/-- The divisibility in a local condition is read on the cell. -/
theorem dvd_iff_cell (hp : p.Prime) {c q i n : ℕ} (hn : n ≠ 0) (hi : i ≤ c) :
    p ^ i ∣ n ↔ i ≤ (cell p c q n).1 := by
  rw [hp.pow_dvd_iff_le_factorization hn]
  change _ ↔ i ≤ min (n.factorization p) c
  omega

/-- The residue in a local condition is read on the cell. -/
theorem residue_of_cell (hp : p.Prime) {c q i n : ℕ} (h : i ≤ (cell p c q n).1) :
    n / p ^ i % q = p ^ ((cell p c q n).1 - i) * (cell p c q n).2 % q := by
  change i ≤ min (n.factorization p) c at h
  change _ = p ^ (min (n.factorization p) c - i) * (n / p ^ min (n.factorization p) c % q) % q
  have d := pow_level_dvd p c n
  generalize min (n.factorization p) c = j at h d ⊢
  have e : n / p ^ i = p ^ (j - i) * (n / p ^ j) := by
    apply Nat.div_eq_of_eq_mul_right (pow_pos hp.pos i)
    rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' h, Nat.mul_div_cancel' d]
  rw [e, Nat.mul_mod_mod]

section Spans
variable (F : Type*) [Field F]

/-- A local condition `p^i ∣ n`, `n/p^i ≡ ρ mod q`, times `(ν_p(n) - i)^k`. -/
def gen (p q k i ρ : ℕ) (n : ℕ+) : F :=
  if p ^ i ∣ (n : ℕ) ∧ (n : ℕ) / p ^ i % q = ρ then
    (((n : ℕ).factorization p : F) - (i : F)) ^ k else 0

/-- The indicator of the cell `κ` times `(ν_p(n) - c)^j`. -/
def loc (p c q : ℕ) (κ : ℕ × ℕ) (j : ℕ) (n : ℕ+) : F :=
  if cell p c q n = κ then (((n : ℕ).factorization p : F) - (c : F)) ^ j else 0

/-- The indicators of cells and the powers `y^j`, `j ≤ k`, on the zero cell. -/
def locSet (p c q k : ℕ) : Set (ℕ+ → F) :=
  {f | ∃ κ ∈ cells c q, ∃ j ≤ k, (j ≠ 0 → κ = (c, 0)) ∧ f = loc F p c q κ j}

/-- The local conditions with the power `k`. -/
def genSet (p c q k : ℕ) : Set (ℕ+ → F) :=
  {f | ∃ i ≤ c, ∃ ρ, f = gen F p q k i ρ}

theorem zero_mem_cells (hp : p.Prime) (c e : ℕ) : (c, 0) ∈ cells c (p ^ e) :=
  mem_union.2 (Or.inr (mem_product.2 ⟨mem_singleton_self _, mem_range.2 (pow_pos hp.pos _)⟩))

theorem gen_mem_span (hp : p.Prime) {c e k i ρ : ℕ} (hi : i ≤ c) :
    gen F p (p ^ e) k i ρ ∈ Submodule.span F (locSet F p c (p ^ e) k) := by
  classical
  let g : ℕ+ → F := gen F p (p ^ e) k i ρ
  let val : ℕ × ℕ → F := fun κ =>
    if h : ∃ n : ℕ+, cell p c (p ^ e) n = κ then g h.choose else 0
  let co : ℕ → F := fun j => if ρ = 0 then ((c : F) - i) ^ (k - j) * (k.choose j : F) else 0
  have key : g = ∑ κ ∈ (cells c (p ^ e)).erase (c, 0), val κ • loc F p c (p ^ e) κ 0 +
      ∑ j ∈ range (k + 1), co j • loc F p c (p ^ e) (c, 0) j := by
    funext n
    rw [Pi.add_apply, Finset.sum_apply, Finset.sum_apply]
    simp only [Pi.smul_apply, smul_eq_mul]
    by_cases z : cell p c (p ^ e) n = (c, 0)
    · rw [Finset.sum_eq_zero, zero_add]
      · have d : p ^ i ∣ (n : ℕ) := (dvd_iff_cell (q := p ^ e) hp n.ne_zero hi).2 (by rw [z]; exact hi)
        have r : (n : ℕ) / p ^ i % p ^ e = 0 := by
          rw [residue_of_cell (c := c) hp (by rw [z]; exact hi), z, mul_zero, Nat.zero_mod]
        change gen F p (p ^ e) k i ρ n = _
        by_cases h : ρ = 0
        · have hc : p ^ i ∣ (n : ℕ) ∧ (n : ℕ) / p ^ i % p ^ e = ρ := ⟨d, r.trans h.symm⟩
          rw [gen, ite_eq_left hc]
          have s : ((n : ℕ).factorization p : F) - i =
              (((n : ℕ).factorization p : F) - c) + ((c : F) - i) := by ring
          rw [s, add_pow]
          refine Finset.sum_congr rfl fun j _ => ?_
          simp only [co, loc]
          rw [ite_eq_left h, ite_eq_left z]
          ring
        · have hc : ¬ (p ^ i ∣ (n : ℕ) ∧ (n : ℕ) / p ^ i % p ^ e = ρ) :=
            fun hc => h (hc.2.symm.trans r)
          rw [gen, ite_eq_right hc]
          refine (Finset.sum_eq_zero fun j _ => ?_).symm
          simp only [co]
          rw [ite_eq_right h, zero_mul]
      · intro κ hκ
        rw [loc, ite_eq_right (fun h => (mem_erase.1 hκ).1 (h.symm.trans z)), mul_zero]
    · have second : ∑ j ∈ range (k + 1), co j * loc F p c (p ^ e) (c, 0) j n = 0 :=
        Finset.sum_eq_zero fun j _ => by rw [loc, ite_eq_right z, mul_zero]
      rw [second, add_zero, Finset.sum_eq_single (cell p c (p ^ e) n)]
      · rw [loc, ite_eq_left rfl, pow_zero, mul_one]
        have ex : ∃ m : ℕ+, cell p c (p ^ e) m = cell p c (p ^ e) n := ⟨n, rfl⟩
        simp only [val]
        rw [dite_eq_left ex]
        have hm := ex.choose_spec
        generalize ex.choose = m at hm ⊢
        have v := val_of_cell hp m.ne_zero n.ne_zero hm (by rw [hm]; exact z)
        have a : p ^ i ∣ (n : ℕ) ↔ p ^ i ∣ (m : ℕ) := by
          rw [dvd_iff_cell (q := p ^ e) hp n.ne_zero hi, dvd_iff_cell (q := p ^ e) hp m.ne_zero hi,
            hm]
        change gen F p (p ^ e) k i ρ n = gen F p (p ^ e) k i ρ m
        unfold gen
        by_cases d : p ^ i ∣ (n : ℕ)
        · have b : (n : ℕ) / p ^ i % p ^ e = (m : ℕ) / p ^ i % p ^ e := by
            rw [residue_of_cell (c := c) hp ((dvd_iff_cell hp n.ne_zero hi).1 d),
              residue_of_cell (c := c) hp ((dvd_iff_cell hp m.ne_zero hi).1 (a.1 d)), hm]
          simp only [a, b, v]
        · rw [ite_eq_right (fun h => d h.1), ite_eq_right (fun h => d (a.2 h.1))]
      · intro κ _ hκ
        rw [loc, ite_eq_right (fun h => hκ h.symm), mul_zero]
      · intro h
        exact absurd (mem_erase.2 ⟨z, cell_mem hp n.ne_zero⟩) h
  change g ∈ _
  rw [key]
  refine Submodule.add_mem _ (Submodule.sum_mem _ fun κ hκ => Submodule.smul_mem _ _
    (Submodule.subset_span ⟨κ, (mem_erase.1 hκ).2, 0, Nat.zero_le _, fun h => absurd rfl h, rfl⟩))
    (Submodule.sum_mem _ fun j hj => Submodule.smul_mem _ _ (Submodule.subset_span
      ⟨(c, 0), zero_mem_cells hp c e, j, Nat.lt_succ_iff.1 (mem_range.1 hj), fun _ => rfl, rfl⟩))

theorem loc_mem_span (hp : p.Prime) {c e k : ℕ} {κ : ℕ × ℕ} (hκ : κ ∈ cells c (p ^ e))
    (hk : k ≠ 0 → κ = (c, 0)) :
    loc F p c (p ^ e) κ k ∈ Submodule.span F (genSet F p c (p ^ e) k) := by
  classical
  -- level `c`: one local condition
  have top (u : ℕ) : loc F p c (p ^ e) (c, u) k = gen F p (p ^ e) k c u := by
    funext n
    unfold loc gen
    have iff : cell p c (p ^ e) n = (c, u) ↔
        p ^ c ∣ (n : ℕ) ∧ (n : ℕ) / p ^ c % p ^ e = u := by
      rw [hp.pow_dvd_iff_le_factorization n.ne_zero]
      constructor
      · intro h
        have h1 : min ((n : ℕ).factorization p) c = c := congrArg Prod.fst h
        have h2 := congrArg Prod.snd h
        simp only [cell, h1] at h2
        exact ⟨by omega, h2⟩
      · rintro ⟨h1, h2⟩
        simp only [cell, min_eq_right h1, h2]
    simp only [iff]
  obtain ⟨i, u⟩ := κ
  rcases mem_union.1 hκ with h | h
  · obtain ⟨h1, h2⟩ := mem_product.1 h
    have hi : i < c := mem_range.1 h1
    obtain ⟨h3, h4⟩ := mem_filter.1 h2
    have hu : u < p ^ e := mem_range.1 h3
    have h4 : Nat.Coprime (p ^ e) u := h4
    have k0 : k = 0 := by
      by_contra bad
      exact hi.ne (congrArg Prod.fst (hk bad))
    subst k0
    rcases Nat.eq_zero_or_pos e with rfl | he
    · -- no residue: a difference of two conditions
      have u0 : u = 0 := by rw [pow_zero] at hu; omega
      subst u0
      have E : loc F p c (p ^ 0) (i, 0) 0 = gen F p (p ^ 0) 0 i 0 - gen F p (p ^ 0) 0 (i + 1) 0 := by
        funext n
        rw [Pi.sub_apply]
        unfold loc gen cell
        simp only [pow_zero, Nat.mod_one, and_true, Prod.mk.injEq,
          hp.pow_dvd_iff_le_factorization n.ne_zero]
        by_cases a : (n : ℕ).factorization p = i
        · rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_right (by omega), sub_zero]
        · by_cases b : i ≤ (n : ℕ).factorization p
          · rw [ite_eq_right (by omega), ite_eq_left b, ite_eq_left (by omega), sub_self]
          · rw [ite_eq_right (by omega), ite_eq_right b, ite_eq_right (by omega), sub_self]
      rw [E]
      exact Submodule.sub_mem _ (Submodule.subset_span ⟨i, hi.le, 0, rfl⟩)
        (Submodule.subset_span ⟨i + 1, hi, 0, rfl⟩)
    · -- a unit residue forces the exponent
      have E : loc F p c (p ^ e) (i, u) 0 = gen F p (p ^ e) 0 i u := by
        funext n
        unfold loc gen
        simp only [pow_zero]
        have iff : cell p c (p ^ e) n = (i, u) ↔
            p ^ i ∣ (n : ℕ) ∧ (n : ℕ) / p ^ i % p ^ e = u := by
          rw [hp.pow_dvd_iff_le_factorization n.ne_zero]
          constructor
          · intro h
            have h1 : min ((n : ℕ).factorization p) c = i := congrArg Prod.fst h
            have h2 := congrArg Prod.snd h
            simp only [cell, h1] at h2
            exact ⟨by omega, h2⟩
          · rintro ⟨h1, h2⟩
            have d : p ^ i ∣ (n : ℕ) := (hp.pow_dvd_iff_le_factorization n.ne_zero).2 h1
            have dq : p ∣ p ^ e := dvd_pow_self p he.ne'
            have nd : ¬ p ∣ (n : ℕ) / p ^ i := by
              intro bad
              have : p ∣ u := by
                rw [← h2]
                exact (Nat.dvd_mod_iff dq).2 bad
              exact hp.one_lt.ne' (Nat.dvd_one.1 (h4 ▸ Nat.dvd_gcd dq this))
            have v := fac_div_pow hp d
            rw [Nat.factorization_eq_zero_of_not_dvd nd] at v
            have lev : min ((n : ℕ).factorization p) c = i := by omega
            simp only [cell, lev, h2]
        simp only [iff]
      rw [E]
      exact Submodule.subset_span ⟨i, hi.le, u, rfl⟩
  · obtain ⟨h1, h2⟩ := mem_product.1 h
    have hi : i = c := mem_singleton.1 h1
    subst hi
    rw [top]
    exact Submodule.subset_span ⟨i, le_rfl, u, rfl⟩

end Spans

end
end CandidateI.Weights
