import ArticleOne.I4DescensoSurvivors
namespace I4Descenso
open ArticleI ArticleI.Manuscript Finset Filter Real Mesh PowerSeries
open scoped Classical
noncomputable section
variable {S : Alphabet} {I : Type} {J D budget Q : ℕ} {ρ δ m η : ℝ}

structure Nodes (M : Mesh S J Q δ ρ m) (cat : Catalogue S budget (boxes S J))
    (I : Type) (N K₀ F : ℕ) [NeZero N] where
  u : (ZMod N)ˣ → Fin (K₀+1) → ℕ
  large : 1 ≤ (Q:ℝ)^ρ
  mono : ∀ a, StrictMono (u a)
  bounds : ∀ a j, (Q:ℝ)^ρ ≤ (u a j:ℝ) ∧ (u a j:ℝ) ≤ 2*(Q:ℝ)^ρ
  residue : ∀ a j, u a j ≡ a.val.val [MOD N]
  prime : ∀ a j, ∀ p ∈ S, ¬p ∣ u a j
  kill : ∀ a j (L : Columns S I) (i : I), L.f i = 0 →
    coeff (u a j*Q) (M.filterSide cat true * M.plus L i) = 0
  test : ∀ a j n, coeff n (M.filterSide cat true) ≠ 0 → ∀ s ∈ Plan.allowed S (Q^2),
    u a j*Q ≡ n [MOD s] → (↑(F*(s/s.gcd Q)):ℝ) ≤ (Q:ℝ)^δ

theorem nodes (hs : PrimeSet S) (h : Parameters S.card D ρ δ m η)
    (cat : Catalogue S budget (boxes S J)) (N K₀ F : ℕ) [NeZero N] :
    ∀ᶠ Q : ℕ in atTop, ∀ M : Mesh S J Q δ ρ m, Nonempty (Nodes M cat I N K₀ F) := by
  filter_upwards [survivors (I := I) hs h cat N (K₀+1) F (NeZero.pos _),
    eventually_ge_atTop (1:ℕ)] with Q grid large
  intro M
  choose u mono read using fun a : (ZMod N)ˣ => grid M _ (ZMod.val_coe_unit_coprime a)
  exact ⟨⟨u,one_le_rpow (by exact_mod_cast large) h.positive.le,mono,
    fun a j => ⟨(read a j).1,(read a j).2.1⟩,fun a j => (read a j).2.2.1,
    fun a j => (read a j).2.2.2.1,fun a j => (read a j).2.2.2.2.1,
    fun a j => (read a j).2.2.2.2.2⟩⟩

variable {N K₀ F f : ℕ} [NeZero N] [NeZero f] {M : Mesh S J Q δ ρ m}
  {cat : Catalogue S budget (boxes S J)}

theorem Nodes.project (G : Nodes M cat I N K₀ F) (hf : f ∣ N)
    (i : (chosenSeeds f).I) (k : Fin (K₀+1)) :
    ∃ l : (ZMod N)ˣ → Fin (K₀+1) → ℂ,
      (∀ (i' : (chosenSeeds f).I) (k' : Fin (K₀+1)) (A : ℂ),
        ∑ a, ∑ j, l a j * (A * component (periodicSeed f k'.val ((chosenSeeds f).v i')) (G.u a j)) =
          if i' = i ∧ k' = k then A else 0) ∧
      ∀ {g : ℕ} [NeZero g] (_hg : g ∣ N) (v : (ZMod g)ˣ → K) (k' : Fin (K₀+1))
        (b c : ℕ) (A : ℂ) (_room : ∀ a j, c < b*G.u a j),
        g ≤ f → (g < f ∨ ∃ p : ℕ, 1 < p ∧ p ∣ g ∧ p ∣ b) →
        (∑ a, ∑ j, l a j * (A * component (periodicSeed g k'.val v) (b*G.u a j-c))) = 0 := by
  let U := (Q:ℝ)^ρ
  have up : 0 < U := zero_lt_one.trans_le G.large
  obtain ⟨_,_,recover⟩ := projectActualPeriodicValues hf i K₀ k (1/U) (by positivity)
  have sep (a) (j j') (ne : j ≠ j') : 1/U ≤ ‖(G.u a j:ℝ)/U-(G.u a j':ℝ)/U‖ := by
    rw [Real.norm_eq_abs,← sub_div,abs_div,abs_of_pos up]
    apply div_le_div_of_nonneg_right _ up.le
    have d := (G.mono a).injective.ne ne
    rw [le_abs]
    rcases lt_or_gt_of_ne d with lt|gt
    · right
      have v : (G.u a j:ℝ)+1 ≤ G.u a j' := by exact_mod_cast lt
      linarith
    · left
      have v : (G.u a j':ℝ)+1 ≤ G.u a j := by exact_mod_cast gt
      linarith
  obtain ⟨l,_,hit,drop⟩ := recover U G.u G.large (fun a j =>
    ⟨(le_div_iff₀ up).mpr (by rw [one_mul]; exact (G.bounds a j).1),
      (div_le_iff₀ up).mpr (G.bounds a j).2⟩) sep (fun a j =>
      ⟨by exact_mod_cast up.trans_le (G.bounds a j).1,G.residue a j⟩)
  refine ⟨l,hit,?_⟩
  intro g inst hg v k' b c A room le why
  by_contra nz
  obtain ⟨lb,lower⟩ := drop hg v k' b c A room nz
  rcases why with lt|⟨p,hp,d,e⟩
  · omega
  exact (Nat.div_lt_self (NeZero.pos g) hp).not_ge ((le.trans (lower p d e)))
end
end I4Descenso
