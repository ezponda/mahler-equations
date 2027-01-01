import Core.Position161
import Core.Finite161
import Core.Top161
import Core.RatJump161
noncomputable section
namespace II161
open II105 II106 II107 II108 II150 II151 II153 Finset PowerSeries
open scoped Classical
variable {K L : Type} [Field K] [CharZero K] [NormedField L]
    {l q m M J v w : ℕ} [hp : Fact l.Prime] [NormedAlgebra ℚ_[l] L]
    {j : K →+* L} {I : Type} {G : I → Type} {N : I → Set (K × K)}
    {t : Data l q I G} {u : Fin m → Index q G N}


open II154 II159
variable {R : Subring K}

open II157 II119

variable {T : Tags N G} {d : Pair l j T J}
variable (g : Grid t j u M J) (a : Model t d) (gp : g.par = a.par)
  (i : Fin g.columns.count) (n : ℕ)
def lower (s : Columns l j G) (i : Fin s.count) (n : ℕ) (k : Fin s.dim) :=
  let b := s.index k
  b.2.val < n ∨ b.2.val = n ∧
    (s.order b.1 < s.order i ∨ s.order b.1 = s.order i ∧ s.wpos b.1 < s.wpos i)
abbrev Poly (C : Type) [Field C] (s : Columns l j G) :=
  MvPolynomial (Fin s.dim) (RatFunc C)
variable (C : Type) [Field C]
def Xs (s : Columns l j G) (C : Type) [Field C] : Fin s.dim → Poly C s := MvPolynomial.X
def keep (s : Columns l j G) (i : Fin s.count) (n : ℕ) (C : Type) [Field C] (k : Fin s.dim) :=
  if lower s i n k then Xs s C k else 0
def cell (s : Columns l j G) (i : Fin s.count) (n : ℕ) (C : Type) [Field C] :=
  (vec s (Xs s C) i).coeff n
omit [CharZero K] in
theorem lowerAt {s : Columns l j G} (i b : Fin s.count) (n k : ℕ) (hk : k < s.len b) :
    lower s i n (s.index.symm ⟨b,⟨k,hk⟩⟩) ↔
      k < n ∨ k = n ∧ (s.order b < s.order i ∨ s.order b = s.order i ∧ s.wpos b < s.wpos i) := by
  unfold lower
  rw [Equiv.apply_symm_apply]
omit [CharZero K] in
theorem kept {s : Columns l j G} (i b : Fin s.count) (n k : ℕ)
    (h : k < n ∨ k = n ∧ (s.order b < s.order i ∨
      s.order b = s.order i ∧ s.wpos b < s.wpos i)) :
    (vec s (keep s i n C) b).coeff k = cell s b k C := by
  simp only [cell,vec,WittVector.coeff_mk]
  split <;> simp [keep,lowerAt,h]
omit [CharZero K] in
theorem dropped {s : Columns l j G} (i b : Fin s.count) (n : ℕ)
    (h : s.order b = s.order i) (w : s.wpos i ≤ s.wpos b) :
    (vec s (keep s i n C) b).coeff n = 0 := by
  simp only [vec,WittVector.coeff_mk]
  split <;> simp [keep,lowerAt,h,not_lt.mpr w]

variable [Algebra (ZMod l) C]
def term (e : Inputs d g i) : Poly C g.columns :=
  let r := circuit g a gp i
  let b := wire g a gp i e
  let x := cell g.columns b n C
  let y := (vec g.columns (keep g.columns i n C) b).coeff n
  if e.1.val = 1 ∨ e.1.val = l then
    MvPolynomial.C (atSite C l j (g.columns.site i) (r.pol e)) ^ (l^n) *
      (if e.1.val = l then x^l - y^l else x-y)
  else 0

theorem support (e : Inputs d g i) (h : term g a gp i n C e ≠ 0) :
    (e.1.val = 1 ∨ e.1.val = l) ∧ e.2.2.2.val = g.columns.order i := by
  by_cases p : e.1.val = 1 ∨ e.1.val = l
  · refine ⟨p,?_⟩
    by_contra hn
    have r := (wired g a gp i e p).2.1
    have E := kept C i (wire g a gp i e) n n
      (Or.inr ⟨rfl,Or.inl (r.trans_lt (lt_of_le_of_ne (earlier e) hn))⟩)
    simp [term,E] at h
  · simp [term,p] at h

variable [CharP C l]
theorem isolate (r : II156.LocalRows C g.columns.dim) (rep : Represents g a gp r)
    (hn : n < g.columns.len i) :
    let k := g.columns.index.symm ⟨i,⟨n,hn⟩⟩
    r.coords k - MvPolynomial.aeval (R:=RatFunc C) (keep g.columns i n C) (r.coords k) =
    (∑ b, term g a gp i n C (top (short t _) b)) +
    ∑ b, term g a gp i n C (top (far t _) b) := by
  intro k
  rw [← sumTop _ (support g a gp i n C)]
  have he := rep k
  unfold k at he
  rw [Equiv.apply_symm_apply] at he
  have E := ratJump (circuit g a gp i) n (r.d k) (r.p k) (r.good k) he
    (Xs g.columns C) (keep g.columns i n C)
    (fun b m h => (kept C i b n m (Or.inl h)).symm)
  have ex : MvPolynomial.aeval (R:=RatFunc C) (Xs g.columns C) (r.coords k) = r.coords k := by
    simp [Xs]
  conv_lhs => lhs; rw [← ex]
  exact E
