import ArticleOne.BArticle
noncomputable section
namespace I6B
open ArticleI MvPolynomial
open scoped Classical
variable {S : Alphabet} {I : Type} [Fintype I] {α : K}

/-- Literal formula (B) with arbitrary degrees and both residue tests. -/
theorem formula_B (hs : Bases S) (ha : InDisc α)
    (M b : I → ℕ) (hm : ∀ i, 0 < M i) (hb : ∀ i, 0 < b i)
    (A : ∀ i, Fin (M i) → (S → Fin (b i)) → MvPolynomial S K) :
    articleB (fun i n => if n = 0 then 0 else
      eval (fun g : S => (padicValNat g.val n : K))
        (A i ⟨n % M i,Nat.mod_lt _ (hm i)⟩
          (fun g => ⟨padicValNat g.val n % b i,Nat.mod_lt _ (hb i)⟩))) α := by
  let D := fun i => Finset.univ.sup (fun r => Finset.univ.sup (fun τ => (A i r τ).totalDegree))
  let a : ∀ i, Weight S (M i) (b i) (D i) := fun i =>
    ⟨hm i,hb i,A i,fun r τ => by
      unfold D
      exact le_trans (Finset.le_sup (f := fun t => (A i r t).totalDegree) (Finset.mem_univ τ))
        (Finset.le_sup (f := fun s => Finset.univ.sup (fun t => (A i s t).totalDegree))
          (Finset.mem_univ r))⟩
  exact corollary_13_1 hs a ha

theorem empty_list_B (ha : InDisc α) :
    articleB (fun (_ : Empty) (_ : ℕ) => (0 : K)) α := by
  let a : Empty → Weight ∅ 1 1 0 := Empty.elim
  have E : (fun i => (a i).seq) = fun (_ : Empty) (_ : ℕ) => (0 : K) := by
    funext i; exact i.elim
  rw [← E]
  exact article_I_B (S := ∅) (by intro p hp; simp at hp) (M := fun _ => 1)
    (b := fun _ => 1) (D := fun _ => 0) a ha

theorem repeated_B {M b : ℕ} (a : Weight S M b 0) (hs : Bases S) (ha : InDisc α) :
    articleB (fun _ : Fin 2 => a.seq) α :=
  corollary_13_1 hs (M := fun _ => M) (b := fun _ => b) (D := fun _ => 0) (fun _ => a) ha
end I6B
