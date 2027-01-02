import CandidateI.Thin.ThinComp

/-!
# Lemma `thincomp`(i): the printed claim from the packets

Article I, proof of Lemma `thincomp`(i) (`papers/I/thin.tex`).

* `claim_classes`: for classes `C c` of a set `𝒫` that are closed under `|a − a'| ≤ G`, of
  diameter `< D ≤ G`, observed (some element `≤ J₀`), covering the elements `≤ J₀`, and for shifts
  `e = 0` or `e ≥ D`, the printed claim holds with `𝒞(e,𝒞') = tauP C 𝒫 e 𝒞'`: these are the
  hypotheses `hτ`, `hτR` of `ob_mul` and `thincomp_i`.
* `pk`: the observed packets built from a finite `𝒫` with the property of Lemma `thinpack`(i)
  (two elements at distance `≤ G` are at distance `< D`, `2D ≤ G`): the coordinates are the
  elements `m ≤ J₀` of `𝒫`, and the coordinate `m` is the packet of `m`. A packet may carry several
  coordinates; this repeats coordinates of `ob` (an injective linear change of the target), and no
  dimension below depends on it.
* `thincomp_i_packets`: Lemma `thincomp`(i) with the claim discharged.
-/

set_option autoImplicit false

namespace CandidateI.Thin.Comp

open PowerSeries Finset

variable {K : Type*} [Field K] {ι : Type*} {O : Type*}

open Classical in
/-- The packet `𝒞(e,𝒞')`: the class of some `n ∈ 𝒫` with `n + e ∈ 𝒞'`, if there is one. -/
noncomputable def tauP (C : ι → Finset ℕ) (P : Set ℕ) (e : ℕ) (c' : ι) : Option ι :=
  if h : ∃ c n, n ∈ P ∧ n + e ∈ C c' ∧ n ∈ C c then some (Classical.choose h) else none

theorem tauP_spec (C : ι → Finset ℕ) (P : Set ℕ) {e : ℕ} {c' c : ι}
    (h : tauP C P e c' = some c) : ∃ n, n ∈ P ∧ n + e ∈ C c' ∧ n ∈ C c := by
  unfold tauP at h
  split_ifs at h with h0
  · obtain rfl := Option.some.inj h
    exact Classical.choose_spec h0

theorem tauP_some (C : ι → Finset ℕ) (P : Set ℕ) {e : ℕ} {c' : ι}
    (h : ∃ c n, n ∈ P ∧ n + e ∈ C c' ∧ n ∈ C c) : ∃ c, tauP C P e c' = some c := by
  unfold tauP
  split_ifs
  exact ⟨_, rfl⟩

/-- **The printed claim** of the proof of Lemma `thincomp`(i), in class form. -/
theorem claim_classes (C : ι → Finset ℕ) (P : Set ℕ) {G D J0 : ℝ} {R : ℕ} (hDG : D ≤ G)
    (hclose : ∀ c, ∀ m ∈ C c, ∀ n ∈ P, |(n : ℝ) - m| ≤ G → n ∈ C c)
    (hdiam : ∀ c, ∀ m ∈ C c, ∀ n ∈ C c, |(n : ℝ) - m| < D)
    (hmin : ∀ c, ∃ m ∈ C c, (m : ℝ) ≤ J0)
    (hcover : ∀ n ∈ P, (n : ℝ) ≤ J0 → ∃ c, n ∈ C c)
    (hrange : J0 + 2 * D ≤ R)
    (EF PA Q : Set ℕ) (hEF : ∀ e ∈ EF, e = 0 ∨ D ≤ e)
    (hsum : ∀ e ∈ EF, ∀ n ∈ PA, e + n ∈ Q) (hQ : ∀ m ∈ Q, m < R → m ∈ P)
    (hPA : ∀ n ∈ PA, n < R → n ∈ P) :
    (∀ e ∈ EF, ∀ c', ∀ n ∈ PA, e + n < R →
      (e + n ∈ C c' ↔ ∃ c, tauP C P e c' = some c ∧ n ∈ C c)) ∧
    (∀ e ∈ EF, ∀ c' c, tauP C P e c' = some c → ∀ n ∈ C c, n ∈ PA → e + n < R) := by
  refine ⟨fun e he c' n hn hR' => ⟨fun hmem => ?_, ?_⟩, ?_⟩
  · have hnP : n ∈ P := hPA n hn (by omega)
    have hex : ∃ c, n ∈ C c := by
      rcases hEF e he with rfl | hDe
      · exact ⟨c', by simpa using hmem⟩
      · obtain ⟨m, hm, hmJ⟩ := hmin c'
        have h1 := (abs_lt.mp (hdiam c' m hm (e + n) hmem)).2
        refine hcover n hnP ?_
        push_cast at h1
        linarith
    obtain ⟨c0, hc0⟩ := hex
    obtain ⟨c, hc⟩ := tauP_some C P (e := e) (c' := c')
      ⟨c0, n, hnP, by rwa [add_comm], hc0⟩
    refine ⟨c, hc, ?_⟩
    obtain ⟨n0, _, hn0e, hn0c⟩ := tauP_spec C P hc
    apply hclose c n0 hn0c n hnP
    have h2 := hdiam c' (n0 + e) hn0e (e + n) hmem
    have e1 : (n : ℝ) - n0 = ((e + n : ℕ) : ℝ) - ((n0 + e : ℕ) : ℝ) := by push_cast; ring
    rw [e1]
    exact h2.le.trans hDG
  · rintro ⟨c, hc, hnc⟩
    obtain ⟨n0, _, hn0e, hn0c⟩ := tauP_spec C P hc
    have hQn : e + n ∈ P := hQ _ (hsum e he n hn) hR'
    apply hclose c' (n0 + e) hn0e (e + n) hQn
    have h2 := hdiam c n0 hn0c n hnc
    have e1 : ((e + n : ℕ) : ℝ) - ((n0 + e : ℕ) : ℝ) = (n : ℝ) - n0 := by push_cast; ring
    rw [e1]
    exact h2.le.trans hDG
  · intro e _ c' c hc n hnc _
    obtain ⟨n0, _, hn0e, hn0c⟩ := tauP_spec C P hc
    obtain ⟨m, hm, hmJ⟩ := hmin c'
    have h1 := (abs_lt.mp (hdiam c n0 hn0c n hnc)).2
    have h2 := (abs_lt.mp (hdiam c' m hm (n0 + e) hn0e)).2
    have h3 : ((e + n : ℕ) : ℝ) < R := by
      push_cast at h1 h2 ⊢
      linarith
    exact_mod_cast h3

/-! ### The observed packets of a finite set -/

open Classical in
/-- The coordinates: the elements `m ≤ J₀` of `𝒫`. -/
noncomputable def obsIdx (Pf : Finset ℕ) (J0 : ℝ) : Finset ℕ := Pf.filter fun m => (m : ℝ) ≤ J0

open Classical in
/-- The packet of the coordinate `m`: the elements of `𝒫` at distance `≤ G` from `m`. -/
noncomputable def pk (Pf : Finset ℕ) (G J0 : ℝ) (m : obsIdx Pf J0) : Finset ℕ :=
  Pf.filter fun n => |(n : ℝ) - (m : ℕ)| ≤ G

/-- The packet hypotheses of `claim_classes` hold for `pk`, from Lemma `thinpack`(i). -/
theorem pk_props (Pf : Finset ℕ) {G D J0 : ℝ} (hG : 0 ≤ G) (hDG : 2 * D ≤ G)
    (hpack : ∀ a ∈ Pf, ∀ b ∈ Pf, |(a : ℝ) - b| ≤ G → |(a : ℝ) - b| < D) :
    (∀ c, ∀ n ∈ pk Pf G J0 c, n ∈ Pf) ∧
    (∀ c, ∀ m ∈ pk Pf G J0 c, ∀ n ∈ (Pf : Set ℕ), |(n : ℝ) - m| ≤ G → n ∈ pk Pf G J0 c) ∧
    (∀ c, ∀ m ∈ pk Pf G J0 c, ∀ n ∈ pk Pf G J0 c, |(n : ℝ) - m| < D) ∧
    (∀ c, ∃ m ∈ pk Pf G J0 c, (m : ℝ) ≤ J0) ∧
    (∀ n ∈ (Pf : Set ℕ), (n : ℝ) ≤ J0 → ∃ c, n ∈ pk Pf G J0 c) := by
  classical
  have hc0 : ∀ c : obsIdx Pf J0, (c : ℕ) ∈ Pf ∧ ((c : ℕ) : ℝ) ≤ J0 := fun c =>
    Finset.mem_filter.mp c.2
  have hmem : ∀ (c : obsIdx Pf J0) n, n ∈ pk Pf G J0 c ↔ n ∈ Pf ∧ |(n : ℝ) - (c : ℕ)| ≤ G :=
    fun c n => by unfold pk; exact Finset.mem_filter
  refine ⟨fun c n hn => ((hmem c n).mp hn).1, fun c m hm n hn hnm => ?_, fun c m hm n hn => ?_,
    fun c => ⟨(c : ℕ), (hmem c (c : ℕ)).mpr ⟨(hc0 c).1, by simpa using hG⟩, (hc0 c).2⟩,
    fun n hn hnJ => ?_⟩
  · obtain ⟨hmP, hmc⟩ := (hmem c m).mp hm
    have h1 := hpack m hmP c (hc0 c).1 hmc
    have h2 := hpack n hn m hmP hnm
    refine (hmem c n).mpr ⟨hn, ?_⟩
    have h3 := abs_sub_le (n : ℝ) (m : ℝ) ((c : ℕ) : ℝ)
    linarith
  · obtain ⟨hmP, hmc⟩ := (hmem c m).mp hm
    obtain ⟨hnP, hnc⟩ := (hmem c n).mp hn
    have h1 := hpack m hmP c (hc0 c).1 hmc
    have h2 := hpack n hnP c (hc0 c).1 hnc
    refine hpack n hnP m hmP ?_
    have h3 := abs_sub_le (n : ℝ) ((c : ℕ) : ℝ) (m : ℝ)
    rw [abs_sub_comm ((c : ℕ) : ℝ) (m : ℝ)] at h3
    linarith
  · have hn' : n ∈ obsIdx Pf J0 := by
      unfold obsIdx
      exact Finset.mem_filter.mpr ⟨hn, hnJ⟩
    exact ⟨⟨n, hn'⟩, (hmem ⟨n, hn'⟩ n).mpr ⟨hn, by simpa using hG⟩⟩

/-- **Lemma `thincomp`(i)** for the observed packets `pk` of a finite set `𝒫` with the property of
Lemma `thinpack`(i): the claim on supports and packets is discharged. Remaining hypotheses: the
range (`J₀ + 2D ≤ R`, `𝒫 ⊂ [0,R)`, printed `R = 2JH`, `J₀ = JH`, `D = ηG/50`), the supports of the
`F_o` (on `EF_o`, shifts `0` or `≥ D`; printed `𝒯_d`, `e ≥ B`) and of `V_l` (on `𝒫_l`), the
sum condition `EF_o + 𝒫_l ⊂ 𝒬` with `𝒬 ∩ [0,R) ⊂ 𝒫` (printed `𝒬 = 𝓔 + 𝒯_L`), and
`F_o V_l ⊂ V_{l+1}`. -/
theorem thincomp_i_packets (Pf : Finset ℕ) (α : K) {G D J0 : ℝ} {R k : ℕ} (hG : 0 ≤ G)
    (hDG : 2 * D ≤ G) (hpack : ∀ a ∈ Pf, ∀ b ∈ Pf, |(a : ℝ) - b| ≤ G → |(a : ℝ) - b| < D)
    (hPfR : ∀ n ∈ Pf, n < R) (hrange : J0 + 2 * D ≤ R)
    (Vl : ℕ → Submodule K K⟦X⟧) (P : ℕ → Set ℕ) (F : O → K⟦X⟧) (EF : O → Set ℕ) (Q : Set ℕ)
    (hEF : ∀ o, ∀ e ∈ EF o, e = 0 ∨ D ≤ e)
    (hsum : ∀ o, ∀ l < k, ∀ e ∈ EF o, ∀ n ∈ P l, e + n ∈ Q) (hQ : ∀ m ∈ Q, m < R → m ∈ Pf)
    (hPl : ∀ l < k, ∀ n ∈ P l, n < R → n ∈ Pf)
    (hF : ∀ o, ∀ e < R, PowerSeries.coeff e (F o) ≠ 0 → e ∈ EF o)
    (hA : ∀ l < k, ∀ A ∈ Vl l, ∀ n < R, PowerSeries.coeff n A ≠ 0 → n ∈ P l)
    (hmul : ∀ o, ∀ l < k, ∀ A ∈ Vl l, F o * A ∈ Vl (l + 1)) :
    (∀ o, ∀ l < k, ∀ A ∈ Vl l, ob (pk Pf G J0) α (F o * A) =
      Tmap α (F o) R (tauP (pk Pf G J0) Pf) (ob (pk Pf G J0) α A)) ∧
    ∃ B : O → Module.End K (Wsub (fun l => (Vl l).map (ob (pk Pf G J0) α)) k),
      (∀ o o', Commute (B o) (B o')) ∧
      ∀ o (w : Wsub (fun l => (Vl l).map (ob (pk Pf G J0) α)) k) (l : Fin (k + 1)),
        (B o w : Fin (k + 1) → obsIdx Pf J0 → K) l =
          if (l : ℕ) = 0 then 0 else
            Tmap α (F o) R (tauP (pk Pf G J0) Pf)
              ((w : Fin (k + 1) → obsIdx Pf J0 → K) (prev l)) := by
  obtain ⟨hsub, hclose, hdiam, hmin, hcover⟩ := pk_props Pf (J0 := J0) hG hDG hpack
  have hD : D ≤ G := by
    have : 0 ≤ D ∨ D < 0 := le_or_gt 0 D
    rcases this with h | h <;> linarith
  have hcl := fun o l (hl : l < k) =>
    claim_classes (pk Pf G J0) (Pf : Set ℕ) hD hclose hdiam hmin hcover hrange (EF o) (P l) Q
      (hEF o) (hsum o l hl) hQ (hPl l hl)
  exact thincomp_i (pk Pf G J0) α (fun c n hn => hPfR n (hsub c n hn)) Vl P F EF
    (fun o => tauP (pk Pf G J0) Pf) hF hA (fun o l hl => (hcl o l hl).1)
    (fun o l hl => (hcl o l hl).2) hmul

end CandidateI.Thin.Comp
