import CandidateI.Trace.RankList
import CandidateI.Trace.JetList
import CandidateI.Nested
import CandidateI.Scales
import CandidateI.Thin.FinalScale
import CandidateI.Thin.ThinPhase

/-!
# Section 9 of Article I: three statements in the form of the article

* `trace_euler`: the limiting support and its traces are the same for `B` and for the symbols `B^{[s]}` of the Euler derivatives.
* `timing_explicit`, `persist_one`: Lemma 9.14, (i) for every `m ≥ 1` with an explicit threshold, and (ii), for divisors nested for `t ≥ 1`.
* `rank_list_choice`: Proposition 9.12 for the numbers `q = p^e` and `c` of every choice of the rotations.
-/

set_option autoImplicit false

open ArticleI ArticleI.Manuscript I4Contacto I4Base.Operators Finset Filter
open CandidateI CandidateI.Thin CandidateI.Thin.Final CandidateI.Thin.Comp
open scoped Classical

namespace CandidateI.Direct
noncomputable section

/-! ### The jets corollary does not change the limiting support -/

section Jets
variable {S : Alphabet} {L : Labels} {T : Type} [Fintype T]

/-- The passage from `B_t` to `B_t^{[j_t]}` does not change the support of the list. -/
theorem listSupport_euler (hs : PrimeSet S) (A : T → L → RowRing S) (j : T → ℕ) :
    listSupport (transformedRows A j) = listSupport A := by
  rw [Trace.JetList.support_iUnion, Trace.JetList.support_iUnion A]
  exact Set.iUnion_congr fun t => Trace.JetList.support_euler hs A j t

/-- `Λ` is the same for `B` and for `B^{[s]}`. -/
theorem limitingSupport_euler (hs : PrimeSet S) (A : T → L → RowRing S) (j : T → ℕ) :
    limitingSupport (transformedRows A j) = limitingSupport A := by
  rw [limitingSupport_eq, limitingSupport_eq, listSupport_euler hs]

/-- So is the trace at every prime. -/
theorem trace_euler (hs : PrimeSet S) (A : T → L → RowRing S) (j : T → ℕ) (p : ℕ) :
    trace (transformedRows A j) p = trace A p := by
  unfold trace
  rw [limitingSupport_euler hs]

end Jets

/-! ### Lemma 9.14 -/

/-- Lemma 9.14 (ii) with nested divisors for times `≥ 1` only, as printed. -/
theorem persist_one {m : ℕ} (D : Fin m → ℝ → ℕ)
    (nest : ∀ i t t', 1 ≤ t → t ≤ t' → D i t ∣ D i t') {γ t t' : ℝ} (hγ0 : 0 < γ) (hγ3 : γ ≤ 3)
    (ht : 1 ≤ t) (no : ∀ x, ¬ Nested.BadRow D γ t x) (h1 : t ≤ t') (h2 : t' ≤ (1 + γ / 3) * t) :
    ∀ x, ¬ Nested.BadRow D (γ / 3) t' x := by
  have e : ∀ u : ℝ, 1 ≤ u → ∀ δ x, Nested.BadRow (fun i v => D i (max 1 v)) δ u x ↔
      Nested.BadRow D δ u x := by
    intro u hu δ x
    simp only [Nested.BadRow, max_eq_right hu]
  have h := Nested.persist (fun i v => D i (max 1 v))
    (fun i u u' hu => nest i _ _ (le_max_left _ _) (max_le_max le_rfl hu)) hγ0 hγ3
    (fun x hx => no x ((e t ht γ x).mp hx)) h1 h2
  exact fun x hx => h x ((e t' (ht.trans h1) _ x).mpr hx)

/-- A closed threshold for Lemma 9.14 (i) and every `m = n + 1 ≥ 1`. -/
def threshold (n : ℕ) (τ ω C₀ : ℝ) : ℝ :=
  if n = 0 then max 1 (max (2 * C₀ / τ + 1) (1 / ω)) else Scales.threshold (n + 1) τ ω C₀

/-- Lemma 9.14 (i) for every `m ≥ 1`, with the explicit threshold and nesting for `t ≥ 1`. -/
theorem timing_explicit (n : ℕ) {τ ω C₀ : ℝ} (hτ : 0 < τ) (hω : 0 < ω)
    (D : Fin (n + 1) → ℝ → ℕ) (β : Fin (n + 1) → ℝ) (pos : ∀ i t, 1 ≤ t → 0 < D i t)
    (nest : ∀ i t t', 1 ≤ t → t ≤ t' → D i t ∣ D i t')
    (hlog : ∀ i t, 1 ≤ t → |Real.log (D i t) - β i * t| ≤ C₀)
    (hβ : ∀ i, i ≠ Fin.last n → 1 - gamm n τ ω ≤ β i) (hβm : τ ≤ β (Fin.last n)) {T : ℝ}
    (hT : threshold n τ ω C₀ ≤ T) :
    ∃ t : ℤ, T ≤ t ∧ (t : ℝ) ≤ (1 + ω) * T ∧ ∀ x, ¬ Nested.BadRow D (gamm n τ ω) t x := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hT' : max 1 (max (2 * C₀ / τ + 1) (1 / ω)) ≤ T := by simpa [threshold] using hT
    have h1 := (le_max_left _ _).trans hT'
    have h2 := (le_max_right _ _).trans hT'
    have := Nested.one (D := D) (C₀ := C₀) hτ hω (fun t ht => pos 0 t ht) (fun t ht => by
      have h := (abs_le.mp (hlog 0 t ht)).1
      have hb : τ ≤ β 0 := hβm
      nlinarith) h1 ((le_max_left _ _).trans h2) ((le_max_right _ _).trans h2)
    exact ⟨⌈T⌉, by simpa [gamm] using this⟩
  · have hγ : gamm n τ ω = Scales.gam (n + 1) τ ω := by simp [gamm, hn.ne']
    rw [threshold, ite_eq_right hn.ne'] at hT
    rw [hγ] at hβ ⊢
    exact Scales.timing n hn hτ hω D β pos nest hlog hβ hβm hT

/-! ### Proposition 9.12 for every choice of the table -/

section Rank
open CandidateI.Trace CandidateI.Trace.RankList
variable {S : Alphabet} {L : Labels} {a r : ℕ} {B : Fin a ⊕ Fin r → L → RowRing S}

/-- `rank_list` for the `q = p^e` and the `c` of every choice of rotations. -/
theorem rank_list_choice (hs : PrimeSet S) {p : ℕ} (hp : p ∈ S) (ad : Adapted hs p B) {α : K}
    (hα : α ≠ 0) {g : ℕ} (xt : Fin g → S → ℝ)
    (htr : Fam.limSupport S (listSupport B) ∩ {y | y ⟨p, hp⟩ = 0} = Set.range xt)
    {gs : Fin (r + 1) → Rot p} {e : ℕ} {c : ℝ} (choice : Choice hs B gs e c) :
    ∀ d : ℕ, 0 < d →
      ∃ J₀ : ℝ, 0 ≤ J₀ ∧ ∀ J : ℝ, J₀ < J → ∀ N : ℕ, 0 < N → ∀ τ ν κ : ℕ → ℝ,
        Fam.FamChoice S (listSupport B) ⟨p, hp⟩ xt c N τ ν κ →
        ∀ σ η : ℝ, 0 < σ → 0 < η → η < 1 / 10 →
        (400 * (4 * (((r + 2) * d : ℕ) : ℝ) + 1) * ((p ^ e : ℕ) : ℝ) / η) ^ 2 ≤ N →
        ∀ᶠ H : ℝ in atTop,
          (∀ j : Fin N, NRAt σ H (fun i =>
            Fam.Dfun S (Fam.bprime S ⟨p, hp⟩ xt (ν j) (τ j) (κ j) i) (Real.log H))) →
          ∃ Ef : Finset ℕ, (∀ j ∈ Ef, (j : ℝ) ≤ H) ∧
            9 / (672 * ((p ^ e : ℕ) : ℝ) * ⌈200 * Real.pi * ((p ^ e : ℕ) : ℝ) / η⌉₊) * H /
              scaleG H ≤ (Ef.card : ℝ) ∧
            PrintedPackets S (listSupport B) ⟨p, hp⟩ (p ^ e) c η J H ((r + 2) * d) Ef ∧
            (let Rd : ℕ := Compression.columnRank d
                (pfSet Ef (Fam.wit S (listSupport B) J H) ((r + 2) * d) (⌊2 * J * H⌋₊ + 1)) Ef
                (scaleG H) (J * H) α (yTail hs B H) (fTail hs B H)
             9 / (672 * ((p ^ e : ℕ) : ℝ) * ⌈200 * Real.pi * ((p ^ e : ℕ) : ℝ) / η⌉₊) /
                  ((r + 1 : ℕ) * a.factorial *
                    ((r * r).factorial : ℝ) ^ (1 / ((r + 1 : ℕ) : ℝ))) *
                (H / scaleG H) * (d : ℝ) ^ (((a + r : ℕ) : ℝ) - r / ((r + 1 : ℕ) : ℝ)) ≤
              1 / ((r + 1 : ℕ) : ℝ) * Ef.card * ((a + d).choose d : ℝ) *
                ((r * r + d).choose d : ℝ) ^ (1 / ((r + 1 : ℕ) : ℝ)) ∧
             1 / ((r + 1 : ℕ) : ℝ) * Ef.card * ((a + d).choose d : ℝ) *
                ((r * r + d).choose d : ℝ) ^ (1 / ((r + 1 : ℕ) : ℝ)) ≤ (Rd : ℝ)) := by
  have hc1 := choice.c_le
  have hq0 : 0 < p ^ e := pow_pos (hs p hp).pos e
  intro d hd
  obtain ⟨J₀, h0, h⟩ := data_of_choice hs hp ad choice d hd
  refine ⟨J₀, h0, fun J hJ N hN τ ν κ hF σ η hσ hη hη' hNL => ?_⟩
  have Jpos : 0 < J := h0.trans_lt hJ
  filter_upwards [h J hJ η hη hη', scales_eventually S Jpos hη',
    Fam.phases_packets_fam (L := (r + 2) * d) S hs (listSupport_smooth hs B) ⟨p, hp⟩ xt htr hc1
      hN hF hq0 Jpos hσ hη hη' hNL] with H hH hsc hPP
  intro hNR
  obtain ⟨hG0, -, -, -, hH0⟩ := hsc
  obtain ⟨P, hPH, hPc, hPpw⟩ := hPP hNR
  have packed : Packed B ⟨p, hp⟩ (p ^ e) c η J H d P := hPpw
  have hGR : (0 : ℝ) < scaleG H := by exact_mod_cast hG0
  exact ⟨P, hPH, hPc, printed_of_packed hη (by linarith) hG0 packed,
    Compression.rank_both (hH P hPH packed.within) hα hd (by positivity) hH0.le hGR hPc⟩

end Rank

end
end CandidateI.Direct
