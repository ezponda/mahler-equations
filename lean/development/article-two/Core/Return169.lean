import Core.Steps169
import Core.Total169
import Core.NoDep169
import Core.Change169
noncomputable section
namespace II169
open II105 II106 II108 II150 II151 II153 II155 II156 II161 Finset MvPolynomial
open scoped Classical
variable {K L : Type} [Field K] [CharZero K] [NormedField L]
    {l q m M J v w : ℕ} [hp : Fact l.Prime] [NormedAlgebra ℚ_[l] L]
    {j : K →+* L} {I : Type} {G : I → Type} {N : I → Set (K × K)}
    {t : Data l q I G} {u : Fin m → Index q G N}

open II164 II166 II168 II154 II159 II162
variable {R : Subring K}

open II157 II119

variable {T : Tags N G} {d : Pair l j T J} {C : Type} [Field C] [Algebra (ZMod l) C]
    {s : Columns l j G} {i : Fin s.count}

variable (g : Grid t j u M J) (a : Model t d) (gp : g.par = a.par)
    (r : LocalRows C g.columns.dim) (rep : Represents g a gp r)
    (w : Setup C q) [CharP C l]

variable [IsAlgClosed C] [Algebra.IsAlgebraic (ZMod l) C]
set_option maxHeartbeats 1500000
attribute [-instance] Subtype.preorder Subtype.partialOrder Subtype.instLE Subtype.instLT in
include rep in
theorem generic [CharP (O C) l] (loc : Local21 t w.world) (cop : Nat.Coprime q l)
    (test : II106.tests C t) (co : Coherent w.a.pos a) : scalarGeneric g.columns w.world := by
  obtain ⟨f⟩ := frame w d
  let s := g.columns
  let S := II150.Scalar s
  let rank (i : S) := ht s i.val
  let : LinearOrder (II150.Scalar s) := LinearOrder.lift' (fun i : S => toLex (rank i,i.val))
    (by intro i j h; exact Subtype.ext (congrArg (fun x => (ofLex x).2) h))
  have lt (i j : S) (h : rank i < rank j) : i < j := show toLex (rank i,i.val) < toLex (rank j,j.val) from Prod.Lex.left _ _ h
  have mono (i j : S) (h : i ≤ j) : rank i ≤ rank j :=
    le_of_not_gt fun H => (lt j i H).not_ge h
  let b (i : S) := Z g a gp f 0 i.val
  apply finish g a gp f
  rw [← Zzero g a gp f]
  intro P Q h
  by_contra hn
  obtain ⟨z,inj,R,nz,bad⟩ := II168.first w.world.inc b
    ⟨P-Q,sub_ne_zero.mpr hn,by rw [map_sub];exact sub_eq_zero.mpr h⟩
  have pos : 0 < lev s z.val := by
    by_contra! hz
    have H (o : Option (Set.Iio z)) : level0 s (initial z o) := by
      change lev s _ = 0
      by_contra h0
      exact (lt _ _ (lowerHt s z.val (initial z o).val
        (lt_of_le_of_lt hz (Nat.pos_of_ne_zero h0)))).not_ge (initial_le z o)
    let e := fun o => (⟨initial z o,H o⟩ : {k // level0 s k})
    have he : Function.Injective e := fun _ _ h => initial_inj z (congrArg Subtype.val h)
    apply nz
    apply rename_injective e he
    rw [map_zero]
    apply start g a gp r rep w f loc cop co
    rw [map_zero,eval₂Hom_rename]
    unfold b at bad
    rw [Zzero] at bad
    exact bad
  let e (i : Set.Iio z) := i.val.val
  have ei : Function.Injective e := Subtype.val_injective.comp Subtype.val_injective
  have le (i : Set.Iio z) := mono i.val z i.property.le
  have cov (k : S) (h : rank k ≤ rank z) (i : S) (hi : rank i < rank k) :
      ∃ j, e j = i.val := ⟨⟨i,lt _ _ (hi.trans_le h)⟩,rfl⟩
  let Xs (x) := Z g a gp f x ∘ e
  let Y (x) := Z g a gp f x z.val
  have ne := weight_ne g w test z.val
  suffices H : Function.Injective (eval₂Hom w.world.inc (b ∘ initial z)) by
    exact nz (H (bad.trans (map_zero _).symm))
  have E : b ∘ initial z = fun o : Option (Set.Iio z) => o.elim (Y 0) (Xs 0) := by
    funext o; cases o <;> rfl
  rw [E]
  refine independent w.world.inc Xs Y inj ?_ (shiftStep g a gp f z.val z.property e ei (cov z le_rfl))
    (hom g a gp r rep w) w.a.τ w.σ (fun x => (w.comm x).symm) hp.out.one_lt ?_
    ⟨_,_,(map_ne_zero w.σ.symm).mpr ne.2,motionStep g a gp r rep f z.val z.property e ei
      (cov z le_rfl) co⟩ (II169.first s) (firstDense g a gp r rep w loc cop test)
    (band g a gp f z.val) (readOut g a gp f z.val) (bandNull g a gp f z.val pos)
    _ _ ne.1 ne.2 (pure g a gp r rep w f z.val z.property cop test) ?_ ?_
  · intro h i
    obtain ⟨p,hp⟩ := shiftStep g a gp f (e i) i.val.property e ei (cov i.val (le i)) h
    refine ⟨X i+p,fun x => ?_⟩
    rw [map_add,eval₂Hom_X']
    exact hp x
  · intro i
    obtain ⟨p,hp⟩ := motionStep g a gp r rep f (e i) i.val.property e ei (cov i.val (le i)) co
    refine ⟨MvPolynomial.C (w.σ.symm (weight g w t.A (e i))) * X i +
      MvPolynomial.C (w.σ.symm (weight g w t.B (e i))) * (X i)^l + p,fun x => ?_⟩
    simp only [map_add,map_mul,map_pow,eval₂Hom_C,eval₂Hom_X']
    exact hp x
  · intro x
    constructor
    · funext i
      have n : e i ≠ z.val := fun h => i.property.ne (Subtype.ext h)
      change Z g a gp f x.val (e i) = Z g a gp f 0 (e i)
      simpa only [ite_eq_right n,add_zero] using Zpure g a gp f z.val x (e i) (le i)
    · simpa only [ite_true] using Zpure g a gp f z.val x z.val le_rfl
  · intro H hd P h
    apply total g a gp f (fun o => (initial z o).val)
      (Subtype.val_injective.comp (initial_inj z)) H hd P
    intro x hx
    have eq : blend g a gp f (shifted g w x) ∘ (fun o => (initial z o).val) =
        fun o : Option (Set.Iio z) => o.elim (Y x) (Xs x) := by funext o; cases o <;> rfl
    rw [eq]
    exact h x hx

theorem allScalar (hq : 2 ≤ q) (cop : Nat.Coprime q l) (test : II106.tests C t)
    (loc : Local21 t w.world) : II166.Scalar t j N hq w := by
  let : CharP (O C) l := (CharP.charP_iff_prime_eq_zero hp.out).mpr (by
    rw [← map_natCast w.world.c,CharP.cast_eq_zero,map_zero])
  intro T J d a co m M e hm he g gp r rep fin
  exact generic g a gp r rep w loc cop test co

variable [Algebra.IsAlgebraic ℚ K] [IsAlgClosed K] [IsAlgClosure ℚ_[l] L]
theorem cor169 (t : Data l q I G) (j : K →+* L) (N : I → Set (K × K))
    (F : ∀ b : Block N, G b.1 → Germ K) (hq : 2 ≤ q) (c : Nat.Coprime q l)
    (tests : II106.tests C t) (s : Setup C q) (loc : Local21 t s.world)
    (nodes : ∀ i, ∀ x ∈ N i, ‖j x.1‖ = 1 ∧ ‖j x.2‖ < 1)
    (sol : ∀ b g, solves t b.1 b.2.val g (F b g))
    (mult : A1 C) : Cor312 q N F :=
  II166.cor166 t j N F hq c tests s loc nodes sol mult (allScalar s hq c tests loc)

variable [Algebra K ℂ] [∀ i, Nonempty (G i)]
theorem main169 (t : Data l q I G) (N : I → Set (K × K))
    (j : K →+* L) (α : K) (mult : A1 C)
    (prop21 : 2 ≤ q → Nat.Coprime q l → tests C t → ∀ s : Setup C q, Local21 t s.world) :
    Main t N C L j α :=
  II166.main166 t N j α mult prop21 fun h c test _ s loc => allScalar s h c test loc
end II169
