import ArticleOne.BInfinite
noncomputable section
namespace I6B
open ArticleI
open scoped Classical
variable {S : Alphabet} {I : Type} [Fintype I] {α : K}

theorem valuation_spec (hs : Bases S) (g : S) {n : ℕ} (p : 0 < n) (j : ℕ) :
    g.val^j ∣ n ↔ j ≤ ν n g :=
  padicValNat_dvd_iff_le_of_ne_one (hs.gt g).ne' p.ne'

theorem common_masks {M b D : I → ℕ} (a : ∀ i, Weight S (M i) (b i) (D i)) :
    ∃ (L c E : ℕ) (v : I → Weight S L c E), 0 < L ∧ 0 < c ∧
      ∀ i, (v i).seq = (a i).seq := by
  let L := ∏ i, M i
  let c := ∏ i, b i
  let E := Finset.univ.sup D
  have pl : 0 < L := Finset.prod_pos fun i _ => (a i).indexPos
  have pc : 0 < c := Finset.prod_pos fun i _ => (a i).maskPos
  let v : I → Weight S L c E := fun i =>
    ⟨pl,pc,fun r τ => (a i).A ⟨r.val%M i,Nat.mod_lt _ (a i).indexPos⟩
      (fun g => ⟨(τ g).val%b i,Nat.mod_lt _ (a i).maskPos⟩),
      fun _ _ => ((a i).bound _ _).trans (Finset.le_sup (f := D) (Finset.mem_univ _))⟩
  refine ⟨L,c,E,v,pl,pc,?_⟩
  intro i
  have m : M i ∣ L := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
  have d : b i ∣ c := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
  funext n
  simp [Weight.seq,v,Nat.mod_mod_of_dvd _ m,Nat.mod_mod_of_dvd _ d]

def articleB (u : I → ℕ → K) (α : K) : Prop :=
  let f := fun i => PowerSeries.mk (u i)
  let y := fun i => ∑' n, embed (u i n) * embed α ^ n
  let r := Module.finrank K (Submodule.span K (Set.range fun i => periods.mkQ (u i)))
  (∀ i, Converges (f i)) ∧
  Algebra.trdeg K (IntermediateField.adjoin K (Set.range y)) = (r : Cardinal) ∧
  complexDegree f = (r : Cardinal) ∧
  RingHom.ker (MvPolynomial.aeval y : MvPolynomial I K →ₐ[K] ℂ).toRingHom =
    Ideal.span {p | ∃ (c : I → K) (z : K),
      Periodic (fun n => ∑ i, c i * u i n) ∧
      HasSum (fun n => embed (∑ i, c i * u i n) * embed α ^ n) (embed z) ∧
      p = (∑ i, MvPolynomial.C (c i) * MvPolynomial.X i) - MvPolynomial.C z}

theorem corollary_13_1 (hs : Bases S) {M b D : I → ℕ}
    (a : ∀ i, Weight S (M i) (b i) (D i)) (ha : InDisc α) :
    articleB (fun i => (a i).seq) α := by
  obtain ⟨L,c,E,v,pl,pc,h⟩ := common_masks a
  rw [← show (fun i => (v i).seq) = fun i => (a i).seq from funext h]
  have V : valuesAt v α = fun i => ∑' n, embed ((v i).seq n) * embed α ^ n := by
    funext i; simp [valuesAt,value,series,term]
  have H := theorem_B v hs pl pc ha
  rw [V] at H
  exact H

theorem article_I_B (hs : PrimeSet S) {M b D : I → ℕ}
    (a : ∀ i, Weight S (M i) (b i) (D i)) (ha : InDisc α) :
    articleB (fun i => (a i).seq) α :=
  corollary_13_1 (prime_bases hs) a ha
end I6B
