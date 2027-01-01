import Exact.Replace

/-! Encode a missing private factor by choosing one small exponent per block. -/
noncomputable section
namespace ArticleI
open scoped Classical
variable {A Y : Type} [CommRing A] [Algebra K A] [Fintype Y]
variable {k r h d B H D : ℕ}

abbrev Blocks (k r : ℕ) := Fin k × Fin (r+1)

def reducedBlock (d : ℕ) (v : Blocks k r → ℕ) :=
  ∀ i, ∃ j, v (i,j) < d

abbrev BlockCode (r d B : ℕ) := Fin (r+1) × Fin d × (Fin r → Fin (B+1))

def decodeBlock (t : BlockCode r d B) : Fin (r+1) → ℕ :=
  Fin.succAboveCases (α:=fun _ => ℕ) t.1 t.2.1.val (fun j => (t.2.2 j).val)

theorem blockCode {v : Fin (r+1) → ℕ} (le : ∀ i, v i ≤ B) (small : ∃ i, v i < d) :
    ∃ t : BlockCode r d B, decodeBlock t = v := by
  obtain ⟨i,e⟩ := small
  refine ⟨(i,⟨_,e⟩,fun j => ⟨_,Nat.lt_succ_of_le (le (i.succAbove j))⟩),?_⟩
  funext j
  by_cases h : j = i
  · subst j;simp [decodeBlock]
  obtain ⟨a,rfl⟩ := Fin.exists_succAbove_eq h
  simp [decodeBlock]

abbrev RowCodes (Y : Type) (k r d B H D : ℕ) :=
  Fin (H+1) × (Y → Fin (D+1)) × (Fin k → BlockCode r d B)

def rowValue (z : A) (y : Y → A) (x : Blocks k r → A) (t : RowCodes Y k r d B H D) :=
  z^t.1.val * powers y (fun i => (t.2.1 i).val) *
    powers x (fun i => decodeBlock (t.2.2 i.1) i.2)

theorem rowCover (z : A) (y : Y → A) (x : Blocks k r → A)
    {w : Blocks k r → ℕ} (hw : ∀ i, 0 < w i) :
    strip z y x H D (fun v => mass w v ≤ B ∧ reducedBlock d v) ≤
      Submodule.span K (Set.range (rowValue (d:=d) (B:=B) (H:=H) (D:=D) z y x)) := by
  apply Submodule.span_mono
  rintro a ⟨j,hj,u,hu,v,⟨le,small⟩,rfl⟩
  have bound (i) : v i ≤ B := by
    have e : w i*v i ≤ mass w v := Finset.single_le_sum (f:=fun i => w i*v i)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    exact (Nat.le_mul_of_pos_left _ (hw i)).trans (e.trans le)
  choose c hc using fun i => blockCode (v:=fun j => v (i,j))
    (fun j => bound (i,j)) (small i)
  refine ⟨(⟨j,Nat.lt_succ_of_le hj⟩,fun i => ⟨u i,Nat.lt_succ_of_le (hu i)⟩,c),?_⟩
  simp [rowValue,hc]

theorem rowCard (Y : Type) [Fintype Y] (k r d B H D : ℕ) :
    Fintype.card (RowCodes Y k r d B H D) =
    (H+1)*((D+1)^Fintype.card Y * (((r+1)*d)^k * (B+1)^(k*r))) := by
  simp only [RowCodes,BlockCode,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,
    ← mul_assoc (r+1) d,mul_pow,← pow_mul,mul_comm r k]
end ArticleI
