import Core.Return162
noncomputable section
namespace II164
open II105 II106 II108 II150 II151 II153 II155 II156 II161 Finset MvPolynomial
open scoped Classical
variable {K L : Type} [Field K] [CharZero K] [NormedField L]
    {l q m M J v w : ℕ} [hp : Fact l.Prime] [NormedAlgebra ℚ_[l] L]
    {j : K →+* L} {I : Type} {G : I → Type} {N : I → Set (K × K)}
    {t : Data l q I G} {u : Fin m → Index q G N}

open II154 II159 II162
variable {R : Subring K}

open II157 II119

variable {T : Tags N G} {d : Pair l j T J} {C : Type} [Field C] [Algebra (ZMod l) C]
    {s : Columns l j G} {i : Fin s.count}

def masked {Ω : Type} [Zero Ω] (s : Columns l j G) (i : Fin s.count) (n : ℕ)
    (x : Fin s.dim → Ω) (k : Fin s.dim) := if lower s i n k then x k else 0

omit [CharZero K] in
theorem masked_eq {Ω : Type} [Zero Ω] (s : Columns l j G) (i : Fin s.count) (n : ℕ)
    (x y : Fin s.dim → Ω) (h : ∀ k, lower s i n k → x k = y k) :
    masked s i n x = masked s i n y := by
  funext k
  unfold masked
  split
  · exact h k ‹_›
  · rfl

omit [CharZero K] [Algebra (ZMod l) C] in
theorem eval_keep (s : Columns l j G) (i : Fin s.count) (n : ℕ)
    (x : Fin s.dim → O C) (P : Poly C s) :
    eval₂Hom (II155.i C) x (aeval (R:=RatFunc C) (keep s i n C) P) =
    eval₂Hom (II155.i C) (masked s i n x) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add,hp,hq]
  | mul_X p k ih =>
    rw [map_mul,map_mul,ih,map_mul,aeval_X]
    by_cases h : lower s i n k <;> simp [keep,masked,h,Xs]

omit [CharZero K] [Algebra (ZMod l) C] in
theorem eval_cell (s : Columns l j G) (i : Fin s.count) (n : ℕ)
    (x : Fin s.dim → O C) :
    eval₂Hom (II155.i C) x (cell s i n C) = (vec s x i).coeff n := by
  by_cases h : n < s.len i <;> simp [cell,vec,h,Xs]

theorem pivot [CharP C l] (g : Grid t j u M J) (a : Model t d) (gp : g.par = a.par)
    (r : LocalRows C g.columns.dim) (rep : Represents g a gp r)
    (i : Fin g.columns.count) (n : ℕ) (hn : n < g.columns.len i) (x : Fin g.columns.dim → O C) :
    let k := g.columns.index.symm ⟨i,⟨n,hn⟩⟩
    act (II155.i C) r x k - act (II155.i C) r (masked g.columns i n x) k =
    II155.i C ((wt C (g.columns.site i) (t.A (g.columns.block i).1) *
      (q : RatFunc C)^g.columns.order i)^(l^n)) * x k +
    if g.columns.order i = 0 then
    ∑ v, II155.i C (vmat C d (wt C (g.columns.site i) (t.B (g.columns.block i).1))
      n (II159.pos g a gp i).1 v) *
      (vec g.columns x (sibling g a gp i (v,(II159.pos g a gp i).2))).coeff n ^ l
    else 0 := by
  intro k
  have E := isolate g a gp i n C r rep hn
  dsimp only at E
  rw [shortSum,farSum] at E
  have H := congrArg (eval₂Hom (II155.i C) x) E
  have ek : (vec g.columns x i).coeff n = x k := by
    rw [vec,WittVector.coeff_mk,dite_eq_left hn]
  split at H <;> simp only [map_sub,eval_keep,map_add,map_mul,map_sum,map_pow,eval_cell,
    ek,eval₂Hom_C,map_zero] at H <;> simp only [act,map_pow,map_mul] <;> split <;> first | exact H | contradiction
end II164
