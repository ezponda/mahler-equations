import Core.Program159
import Core.Size159
noncomputable section
namespace II159
open II105 II106 II107 II108 II150 II151 II153 Finset PowerSeries
open scoped Classical
variable {K L : Type} [Field K] [CharZero K] [NormedField L]
    {l q m M J v w : ℕ} [hp : Fact l.Prime] [NormedAlgebra ℚ_[l] L]
    {j : K →+* L} {I : Type} {G : I → Type} {N : I → Set (K × K)}
    {t : Data l q I G} {u : Fin m → Index q G N}


open II154.Raw
variable {R : Subring K}

open II157 II119

open II154
variable {T : Tags N G} {d : Pair l j T J}
  (g : Grid t j u M J) (a : Model t d) (gp : g.par = a.par) (i : Fin g.columns.count)

def pos : Rect d.P d.Q :=
  (⟨g.columns.vpos i,(bounds g a gp i).1⟩,⟨g.columns.wpos i,(bounds g a gp i).2.1⟩)

abbrev Inputs (d : Pair l j T J) (g : Grid t j u M J) (i : Fin g.columns.count) :=
  Terms t d (g.columns.block i).1 (g.columns.order i)

def wire (e : Inputs d g i) :=
  if h : (if e.1.val = 1 ∨ e.1.val = l then 0 else 1) < g.columns.len i then
    Classical.choose (locate g a gp i e.1 e.2.1 _ (earlier e) h)
  else i

def circuit : Row l j g.columns i where
  A := Inputs d g i
  fin := inferInstance
  seed := diff (g.columns.order i) (src j d.P d.Q t (g.columns.block i).1
    (g.columns.block i).2 (pos g a gp i))
  pol := factor t d (g.columns.block i).1 (g.columns.order i) (pos g a gp i)
  branch e := e.1.val
  wire := wire g a gp i

theorem connected (hq : 2 ≤ q) (e : Inputs d g i) (n : ℕ)
    (h : n + (if e.1.val = 1 ∨ e.1.val = l then 0 else 1) < g.columns.len i) :
    n < g.columns.len (wire g a gp i e) ∧
    argument g.columns (wire g a gp i e) =
      feed hq a (g.columns.block i) (g.columns.site i) (g.columns.pos i) e := by
  have H := lt_of_le_of_lt (Nat.le_add_left _ n) h
  have E := Classical.choose_spec (locate g a gp i e.1 e.2.1 _ (earlier e) H)
  unfold wire
  rw [dite_eq_left H]
  obtain ⟨hb,hm,ho,hv,hw,hl⟩ := E
  refine ⟨by omega,?_⟩
  have rawEq : g.columns.raw = a.par.raw := congrArg Parameters.raw gp
  simp only [argument,feed,diff,raw,hb,hm,ho,hv,hw,rawEq]

theorem fits (t : Data l q I G) (a : Model t d) :
    ∃ B, ∀ {m M} {u : Fin m → Index q G N} (g : Grid t j u M J)
      (gp : g.par = a.par), activeBlocks u ⊆ projected T →
        ∀ i, (circuit g a gp i).fits B := by
  obtain ⟨B,h⟩ := uniform t d
  refine ⟨B,?_⟩
  intro m M u g gp sub i
  exact h _ (sub (g.enum i).1.property) _ (bounds g a gp i).2.2 (pos g a gp i)


theorem uncut (hq : 2 ≤ q) (co : Coherent hq a) :
    argument g.columns i =
      expand (g.columns.site i) (g.columns.pos i).ne' (circuit g a gp i).seed +
      ∑ e : Inputs d g i, (scale l e.1.val : PowerSeries (base l j)) *
        expand (g.columns.site i) (g.columns.pos i).ne'
          ((circuit g a gp i).pol e : PowerSeries (base l j)) *
        (let F := expand q (by omega)
          (feed hq a (g.columns.block i) (g.columns.site i) (g.columns.pos i) e)
         if e.1.val = l then expand l hp.out.ne_zero F else F) := by
  have E : argument g.columns i =
      expand (g.columns.site i) (g.columns.pos i).ne'
        (diff (g.columns.order i) (raw a (g.columns.block i) (pos g a gp i))) := by
    have H : g.columns.raw = a.par.raw := congrArg Parameters.raw gp
    simp only [argument,diff,raw,pos,H]
  rw [E,flat hq a co,map_add,map_sum]
  congr 1
  apply sum_congr rfl
  intro e _
  rw [map_mul,map_mul,map_natCast,comb (l:=l) _ (g.columns.pos i) hq _
    (letter t _ hq _ e.1.property)]
  rfl


variable (C : Type) [Field C] [Algebra (ZMod l) C] [CharP C l]
theorem execute (hq : 2 ≤ q) (co : Coherent hq a) :
    WittVector.truncate (g.columns.len i) (redLift l j C (argument g.columns i)) =
    WittVector.truncate (g.columns.len i)
      ((circuit g a gp i).run (redLift l j C)
        (fun k => expand q (by omega) (reduced C g.columns k))) := by
  rw [uncut g a gp i hq co,Row.run,map_add,map_sum,map_add,map_sum,map_add,map_sum]
  congr 1
  apply sum_congr rfl
  intro e _
  rw [map_mul (redLift l j C),map_mul (redLift l j C),map_natCast]
  simp only [apply_ite (redLift l j C),redShift]
  let : CharP (PowerSeries C) l := ⟨fun n => by
    rw [← map_natCast (PowerSeries.C : C →+* PowerSeries C),
      map_eq_zero_iff _ PowerSeries.C_injective, CharP.cast_eq_zero_iff C l]⟩
  refine cut _ e.1.val _ (vec g.columns (fun k => expand q (by omega) (reduced C g.columns k))
      (wire g a gp i e)) ?_ _
  intro n hn
  obtain ⟨le,E⟩ := connected g a gp i hq e n hn
  rw [redVec C _ q _ _ _ le,E]
