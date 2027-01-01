import ArticleOne.I4ContactoAngleResonance
import ArticleOne.I4ContactoAverage
open Real Finset Matrix
open scoped Classical
namespace I4Contacto.Angles
noncomputable section
variable {σ ι α : Type} {H : ℕ} {ε δ B : ℝ}

def failures (J : Finset σ) (I : Finset ι) (row : σ → (Option ↥I → ℤ) → Prop)
    (x : Option ↥I → ℝ) (δ : ℝ) :=
  J.filter fun j => ∃ a : Option ↥I → ℤ, row j a ∧ ∃ k : ℤ, |(∑ u, (a u:ℝ)*x u)-k| ≤ δ

def regularRows (J : Finset σ) (I : Finset ι) (row : σ → (Option ↥I → ℤ) → Prop)
    (H : ℕ) (B : ℝ) :=
  ∀ (e : Option ↥I ↪ ↥J) (A : Matrix (Option ↥I) (Option ↥I) ℤ),
    (∀ i, row (e i).val (A i)) →
    A.det ≠ 0 ∧ A.det.natAbs ≤ H ∧ ∀ i, |(A.adjugate none i:ℝ)| ≤ B

theorem fewFailures (J : Finset σ) (I : Finset ι) (row : σ → (Option ↥I → ℤ) → Prop)
    (x : Option ↥I → ℝ) (adm : admissible H ε (x none)) (pd : 0 ≤ δ)
    (budget : (I.card+1:ℝ)*(B*δ) ≤ ε) (reg : regularRows J I row H B) :
    (failures J I row x δ).card ≤ I.card := by
  by_contra! h
  let T := failures J I row x δ
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Option ↥I) ≤ Fintype.card ↥T by simpa [T] using Nat.succ_le_of_lt h)
  let f : Option ↥I ↪ ↥J := ⟨fun i => ⟨(e i).val,(mem_filter.mp (e i).property).1⟩,
    fun _ _ g => e.injective (Subtype.ext (congrArg (fun z : ↥J => z.val) g))⟩
  choose a ha k hk using fun i => (mem_filter.mp (e i).property).2
  let A : Matrix (Option ↥I) (Option ↥I) ℤ := Matrix.of a
  obtain ⟨nz,cap,minor⟩ := reg f A ha
  exact noResonance A none x adm nz cap minor pd (by simpa using budget) k hk

theorem commonRay (angles : Finset α) (J : Finset σ) (R : Finset ι)
    (row : ∀ I : Finset ι, σ → (Option ↥I → ℤ) → Prop)
    (x : α → ∀ I : Finset ι, Option ↥I → ℝ)
    (non : angles.Nonempty) (many : 2*(∑ I ∈ R.powerset, I.card) < J.card)
    (adm : ∀ a ∈ angles, ∀ I ∈ R.powerset, admissible H ε (x a I none)) (pd : 0 ≤ δ)
    (budget : ∀ I ∈ R.powerset, (I.card+1:ℝ)*(B*δ) ≤ ε)
    (reg : ∀ I ∈ R.powerset, regularRows J I (row I) H B) :
    ∃ j ∈ J, angles.card < 2*(angles.filter fun a =>
      ∀ I ∈ R.powerset, j ∉ failures J I (row I) (x a I) δ).card :=
  commonScale angles J R.powerset Finset.card (fun a I => failures J I (row I) (x a I) δ)
    non many (fun a ha I hi => fewFailures J I _ _ (adm a ha I hi) pd (budget I hi) (reg I hi))
