import CandidateII.Joint.LongZero
import Core.Solve161
import Core.Orbit164
import Core.Higher164
import Core.Project164
import Core.Rank162
import Core.Pull162
import Core.Return162

/-!
# Lifting to all Witt levels, under the longer test

These declarations repeat declarations of the stable library, under the same names in the namespace
`CandidateII.Joint.Long`, with a weaker hypothesis. Originals:

* `Core.Solve161`: `II161.solve`, `II161.allInt`, `II161.systemFinite`.
* `Core.Orbit164`: `II164.solveOrbit`.
* `Core.Higher164`: `II164.higher`.
* `Core.Project164`: `II164.liftBottom`, `II164.liftDensity`.
* `Core.Rank162`: `II162.linear`.
* `Core.Pull162`: `II162.transfer`.
* `Core.Return162`: `II162.translate`.

Difference: `Long.LocalChain long` (see `LongDefs`) replaces `II150.Local21`, and `Long.NonzeroWeights` replaces
`II106.tests`. The parameter `long` says that a chain has more than one position. The
arguments are unchanged; the declarations are repeated because they call those of `LongZero` or take `II106.tests`.
Written by a script from the stable sources. The originals follow: `II150.Local21` implies `Long.LocalChain long`
for every `long` (`Long.localChain_of_local21`), and `LongOriginals` derives the last original of each module.
-/

set_option autoImplicit false

noncomputable section

/-! From `II161` (`Solve161`). -/
section
open II161 II105 II106 II107 II108 II150 II151 II153 Finset PowerSeries II154 II159 II157 II119
namespace CandidateII.Joint.Long.II161
open scoped Classical
variable {K L : Type} [Field K] [CharZero K] [NormedField L]
    {l q m M J v w : ℕ} [hp : Fact l.Prime] [NormedAlgebra ℚ_[l] L]
    {j : K →+* L} {I : Type} {G : I → Type} {N : I → Set (K × K)}
    {t : Data l q I G} {u : Fin m → Index q G N}

variable {R : Subring K}

variable {T : Tags N G} {d : Pair l j T J}
variable (g : Grid t j u M J) (a : Model t d) (gp : g.par = a.par)
  (i : Fin g.columns.count) (n : ℕ)

variable {C : Type} [Field C] [Algebra (ZMod l) C] [CharP C l]

variable (r : II156.LocalRows C g.columns.dim) (rep : Represents g a gp r)
include rep in
theorem solve (hn : n < g.columns.len i) (ih : prior g r i n)
    (cop : Nat.Coprime q l) (tests : NonzeroWeights C t) :
    IsIntegral (out r.coords) (cell g.columns i n C) := by
  let c := (g.columns.block i).1
  have nz := (tests c)
  have A := wt_ne C _ _ (g.columns.pos i) (mul_ne_zero_iff.mp nz).1
  have B := wt_ne C _ _ (g.columns.pos i) (mul_ne_zero_iff.mp nz).2
  by_cases h : g.columns.order i = 0
  · let z := II159.pos g a gp i
    let x := fun v : Fin d.P.natDegree =>
      cell g.columns (sibling g a gp i (v,z.2)) n C
    let F := RatFunc C
    let : CharP (Poly C g.columns) l :=
      (CharP.charP_iff_prime_eq_zero hp.out).mpr (by
        rw [← map_natCast (MvPolynomial.C : F →+* Poly C g.columns),CharP.cast_eq_zero,map_zero])
    let M := Matrix.of (vmat C d (wt C (g.columns.site i) (t.B c)) n)
    have inv : IsUnit M := pivot d.P d.p d.p0 d.unit
      (RatFunc.C.comp (redCoeffs l j C)) _ B n
    suffices E : IsIntegral (out r.coords) (x z.1) by
      unfold x at E
      rw [Prod.mk.eta,sib_self] at E
      exact E
    apply block (l:=l) (out r.coords) M inv (wt C (g.columns.site i) (t.A c) ^ (l^n)) x
    intro v
    obtain ⟨hb,hs,ho,hl,hz⟩ := sib_fields g a gp i (v,z.2)
    have hp' : prior g r (sibling g a gp i (v,z.2)) n := by
      intro k hk
      apply ih k
      simp only [lower,ho,sibW] at hk
      exact hk
    have H := headInt g a gp _ n r rep (hl.trans_gt hn) hp'
    simp only [hb,hs,ho,h,hz,ite_true,pow_zero,mul_one,sib_sib] at H
    exact H
  have E := headInt g a gp i n r rep hn ih
  rw [ite_eq_right h,add_zero] at E
  let w := (wt C (g.columns.site i) (t.A c) * (q : RatFunc C)^g.columns.order i)^(l^n)
  have ne : (q : RatFunc C) ≠ 0 := by
    rw [Ne,CharP.cast_eq_zero_iff (RatFunc C) l]
    exact hp.out.coprime_iff_not_dvd.mp cop.symm
  have nw : w ≠ 0 := pow_ne_zero _ (mul_ne_zero A (pow_ne_zero _ ne))
  have hi : IsIntegral (out r.coords) (MvPolynomial.C w⁻¹ : Poly C g.columns) :=
    isIntegral_algebraMap (R:=out r.coords) (x:=algebraMap (RatFunc C) (out r.coords) w⁻¹)
  change IsIntegral _ (MvPolynomial.C w * cell g.columns i n C) at E
  have H := hi.mul E
  rw [← mul_assoc,← map_mul,inv_mul_cancel₀ nw,map_one,one_mul] at H
  exact H

include rep in
theorem allInt (cop : Nat.Coprime q l) (tests : NonzeroWeights C t)
    (k : Fin g.columns.dim) : IsIntegral (out r.coords) (Xs g.columns C k) := by
  let b := g.columns.index k
  have E : cell g.columns b.1 b.2.val C = Xs g.columns C k := by
    unfold cell vec
    rw [WittVector.coeff_mk,dite_eq_left b.2.isLt]
    change Xs _ _ (g.columns.index.symm (g.columns.index k)) = _
    rw [Equiv.symm_apply_apply]
  rw [← E]
  apply solve g a gp _ _ r rep b.2.isLt _ cop tests
  intro u hu
  exact allInt cop tests u

termination_by ((g.columns.index k).2.val,g.columns.order (g.columns.index k).1,
  g.columns.wpos (g.columns.index k).1)
decreasing_by
  unfold lower at hu
  dsimp only [b] at hu
  rcases hu with h|⟨h,h'|⟨h',h''⟩⟩
  · exact Prod.Lex.left _ _ h
  · rw [h]; exact Prod.Lex.right _ (Prod.Lex.left _ _ h')
  · rw [h,h']; exact Prod.Lex.right _ (Prod.Lex.right _ h'')

include rep in
theorem systemFinite (cop : Nat.Coprime q l) (tests : NonzeroWeights C t) :
    (MvPolynomial.aeval (R:=RatFunc C) r.coords).toRingHom.Finite :=
  II161.finite r.coords (allInt g a gp r rep cop tests)

end CandidateII.Joint.Long.II161
end

/-! From `II164` (`Orbit164`). -/
section
open II164 II105 II106 II108 II150 II151 II153 II155 II156 II161 Finset MvPolynomial II154 II159 II162 II157 II119
namespace CandidateII.Joint.Long.II164
open scoped Classical
variable {K L : Type} [Field K] [CharZero K] [NormedField L]
    {l q m M J v w : ℕ} [hp : Fact l.Prime] [NormedAlgebra ℚ_[l] L]
    {j : K →+* L} {I : Type} {G : I → Type} {N : I → Set (K × K)}
    {t : Data l q I G} {u : Fin m → Index q G N}

variable {R : Subring K}

variable {T : Tags N G} {d : Pair l j T J} {C : Type} [Field C] [Algebra (ZMod l) C]
    {s : Columns l j G} {i : Fin s.count}

variable (g : Grid t j u M J) (a : Model t d) (gp : g.par = a.par)
    (r : LocalRows C g.columns.dim) (rep : Represents g a gp r)
    (w : Setup C q) [CharP C l]

variable [CharP (O C) l] [IsAlgClosed C]
theorem solveOrbit (cop : Nat.Coprime q l) (tests : NonzeroWeights C t)
    (n : ℕ) (z : Fin g.columns.count → O C) :
    ∃ x : Fin g.columns.count → O C, ∀ i,
      II164.diag g a gp i n (fun v => x (shift g a gp i v)) = z i := by
  have H (i : Fin g.columns.count) : ∃ x : Fin d.P.natDegree → O C,
      ∀ v, II164.diag g a gp (shift g a gp i v) n x = z (shift g a gp i v) := by
    let c := (g.columns.block i).1
    have nz := (tests c)
    have A := wt_ne C _ _ (g.columns.pos i) (mul_ne_zero_iff.mp nz).1
    have B := wt_ne C _ _ (g.columns.pos i) (mul_ne_zero_iff.mp nz).2
    let D := (wt C (g.columns.site i) (t.A c) * (q : RatFunc C)^g.columns.order i)^(l^n)
    have ne : (q : RatFunc C) ≠ 0 := by
      rw [Ne,CharP.cast_eq_zero_iff (RatFunc C) l]
      exact hp.out.coprime_iff_not_dvd.mp cop.symm
    have nw : D ≠ 0 := pow_ne_zero _ (mul_ne_zero A (pow_ne_zero _ ne))
    by_cases h : g.columns.order i = 0
    · obtain ⟨x,hx⟩ := mooreApply C d n D _ nw B (fun v => z (shift g a gp i v))
      refine ⟨x,fun v => ?_⟩
      obtain ⟨b,s,o,_,p⟩ := sib_fields g a gp i (v,(II159.pos g a gp i).2)
      unfold II164.diag shift
      rw [b,s,o,p,ite_eq_left h]
      exact hx v
    · have hD : II155.i C D ≠ 0 := (map_ne_zero_iff _ (II155.i C).injective).mpr nw
      refine ⟨fun v => z (shift g a gp i v) / II155.i C D, fun v => ?_⟩
      obtain ⟨b,s,o,_,p⟩ := sib_fields g a gp i (v,(II159.pos g a gp i).2)
      unfold II164.diag shift
      rw [b,s,o,p,ite_eq_right h,add_zero]
      exact mul_div_cancel₀ _ hD
  choose X hX using H
  let root (i : Fin g.columns.count) : Fin d.P.natDegree :=
    ⟨0,Nat.zero_lt_of_lt (II159.pos g a gp i).1.isLt⟩
  refine ⟨fun i => X (shift g a gp i (root i)) (II159.pos g a gp i).1,fun i => ?_⟩
  have E := hX (shift g a gp i (root i)) (II159.pos g a gp i).1
  rw [shift_shift,shift_same] at E
  simp only [shift_shift,shift_pos]
  exact E

end CandidateII.Joint.Long.II164
end

/-! From `II164` (`Higher164`). -/
section
open II164 II105 II106 II108 II150 II151 II153 II155 II156 II161 Finset MvPolynomial II154 II159 II162 II157 II119
namespace CandidateII.Joint.Long.II164
open scoped Classical
variable {K L : Type} [Field K] [CharZero K] [NormedField L]
    {l q m M J v w : ℕ} [hp : Fact l.Prime] [NormedAlgebra ℚ_[l] L]
    {j : K →+* L} {I : Type} {G : I → Type} {N : I → Set (K × K)}
    {t : Data l q I G} {u : Fin m → Index q G N}

variable {R : Subring K}

variable {T : Tags N G} {d : Pair l j T J} {C : Type} [Field C] [Algebra (ZMod l) C]
    {s : Columns l j G} {i : Fin s.count}

variable (g : Grid t j u M J) (a : Model t d) (gp : g.par = a.par)
    (r : LocalRows C g.columns.dim) (rep : Represents g a gp r)
    (w : Setup C q) [CharP C l]

variable [CharP (O C) l] [IsAlgClosed C]

include rep in
theorem higher (cop : Nat.Coprime q l) (tests : NonzeroWeights C t)
    (x y : Fin g.columns.dim → O C)
    (h : ∀ k, (g.columns.index k).2.val = 0 → act (II155.i C) r x k = y k) :
    ∃ z, (∀ k, (g.columns.index k).2.val = 0 → z k = x k) ∧ act (II155.i C) r z = y := by
  let s := g.columns
  let ht (k : Fin s.dim) := height s (s.index k).1 (s.index k).2.val
  let F := act (II155.i C) r
  have H (b : ℕ) : ∃ z, (∀ k, (s.index k).2.val = 0 → z k = x k) ∧
      ∀ k, (s.index k).2.val = 0 ∨ ht k < b → F z k = y k := by
    induction b with
    | zero =>
      exact ⟨x,fun _ _ => rfl,fun k hk => h k (hk.resolve_right (Nat.not_lt_zero _))⟩
    | succ b ih =>
      obtain ⟨z,hz,ok⟩ := ih
      let target (n : ℕ) (i : Fin s.count) :=
        if hn : n < s.len i then
          let k := s.index.symm ⟨i,⟨n,hn⟩⟩
          y k - F (masked s i n z) k
        else 0
      choose X hx using fun n => solveOrbit g a gp cop tests n (target n)
      let update (i : Fin s.count) (n : ℕ) := n ≠ 0 ∧ height s i n = b
      let z' (k : Fin s.dim) := if update (s.index k).1 (s.index k).2.val
        then X (s.index k).2.val (s.index k).1 else z k
      have same (k : Fin s.dim) (e : (s.index k).2.val = 0 ∨ ht k < b) : z' k = z k := by
        apply ite_eq_right
        unfold update
        unfold ht at e
        omega
      refine ⟨z',fun k e => (same k (.inl e)).trans (hz k e),?_⟩
      intro k
      obtain ⟨⟨i,n,hn⟩,rfl⟩ := s.index.symm.surjective k
      have lv (i : Fin s.count) (h : n < s.len i) :
          (s.index (s.index.symm ⟨i,⟨n,h⟩⟩)).2.val = n := by rw [Equiv.apply_symm_apply]
      simp only [ht,lv,Equiv.apply_symm_apply]
      intro e
      have mask : masked s i n z' = masked s i n z := by
        apply masked_eq
        intro k hk
        have L := lower_height s i n k hk
        apply same
        unfold ht
        unfold lower at hk
        dsimp only at hk
        omega
      have V (v : Fin d.P.natDegree) :
          (vec s z' (shift g a gp i v)).coeff n =
          if update i n then X n (shift g a gp i v) else (vec s z (shift g a gp i v)).coeff n := by
        have hn' : n < s.len (shift g a gp i v) := by
          unfold s shift
          rw [(sib_fields g a gp _ _).2.2.2.1]
          exact hn
        simp only [vec,WittVector.coeff_mk,dite_eq_left hn',z',lv,Equiv.apply_symm_apply,update]
        rw [show height s (shift g a gp i v) n = height s i n from shift_height g a gp i v n]

      let k := s.index.symm ⟨i,⟨n,hn⟩⟩
      have D : F z' k - F (masked s i n z') k =
          II164.diag g a gp i n (fun v => (vec s z' (shift g a gp i v)).coeff n) :=
        II164.diagonal g a gp r rep i n hn z'
      rw [mask] at D
      change F z' k = y k
      rw [← sub_left_inj (a := F (masked s i n z) k)]
      rw [D]
      by_cases U : update i n
      · simp only [V,ite_eq_left U]
        have T := hx n i
        simp only [target,dite_eq_left hn] at T
        exact T
      · simp only [V,ite_eq_right U]
        have old : F z k = y k := by
          apply ok
          simp only [k,ht,lv,Equiv.apply_symm_apply]
          unfold update at U
          omega
        rw [← old]
        exact (II164.diagonal g a gp r rep i n hn z).symm
  obtain ⟨z,hz,hf⟩ := H (s.dim+1)
  refine ⟨z,hz,funext fun k => hf k (.inr ?_)⟩
  exact Nat.lt_succ_of_le (by simpa [ht,height] using
    (Finset.card_filter_le (univ : Finset (Fin s.dim))
      (lower s (s.index k).1 (s.index k).2.val)))

end CandidateII.Joint.Long.II164
end

/-! From `II164` (`Project164`). -/
section
open II164 II105 II106 II108 II150 II151 II153 II155 II156 II161 Finset MvPolynomial II154 II159 II162 II157 II119
namespace CandidateII.Joint.Long.II164
open scoped Classical
variable {K L : Type} [Field K] [CharZero K] [NormedField L]
    {l q m M J v w : ℕ} [hp : Fact l.Prime] [NormedAlgebra ℚ_[l] L]
    {j : K →+* L} {I : Type} {G : I → Type} {N : I → Set (K × K)}
    {t : Data l q I G} {u : Fin m → Index q G N}

variable {R : Subring K}

variable {T : Tags N G} {d : Pair l j T J} {C : Type} [Field C] [Algebra (ZMod l) C]
    {s : Columns l j G} {i : Fin s.count}

variable (g : Grid t j u M J) (a : Model t d) (gp : g.par = a.par)
    (r : LocalRows C g.columns.dim) (rep : Represents g a gp r)
    (w : Setup C q) [CharP C l]

variable [CharP (O C) l] [IsAlgClosed C]
include rep in
theorem liftBottom (cop : Nat.Coprime q l) (tests : NonzeroWeights C t)
    (x : Fin g.columns.dim → O C) (y : Fin g.columns.count → O C)
    (h : bottom g r w y = project g x) :
    ∃ z, project g z = y ∧ advance g.columns r w z = x := by
  unfold bottom at h
  rw [sub_eq_iff_eq_add,← project_plus] at h
  obtain ⟨z,hz,eq⟩ := higher g a gp r rep cop tests _ _ (project_eq g _ _ h)
  refine ⟨w.world.σ.symm ∘ z,?_,untranslate g r w x _ ?_⟩
  · funext i
    unfold project
    rw [Function.comp_apply,hz _ (by rw [Equiv.apply_symm_apply])]
    simp [seed]
  · rwa [show w.world.σ ∘ (w.world.σ.symm ∘ z) = z by ext; simp]

include rep in
theorem liftDensity (cop : Nat.Coprime q l) (tests : NonzeroWeights C t)
    (first : II150.dense {y | ∃ n : ℕ, 0 < n ∧ (bottom g r w)^[n] y = 0}) :
    II150.dense (kernels g.columns w.world (r.sys 0)) := by
  apply layers g.columns (fun i => (g.layout i).2.1) (kernels g.columns w.world (r.sys 0))
    ⟨1,by decide,advance_zero g r w⟩ (kernel_add g a gp r rep w)
  intro P van
  apply first P
  rintro y ⟨n,hn,hy⟩
  obtain ⟨z,hz,e⟩ := liftKernel _ _ _ rfl (liftBottom g a gp r rep w cop tests) n y hy
  have H := van z ⟨n,hn,e⟩
  have he : (fun i => (vec g.columns z i).coeff 0) = project g z := by
    funext i
    simp [project,vec,(g.layout i).2.1]
  rwa [he,hz] at H

end CandidateII.Joint.Long.II164
end

/-! From `II162` (`Rank162`). -/
section
open II162 II105 II106 II107 II108 II150 II151 II153 Finset PowerSeries II154 II159 II157 II119 II161
namespace CandidateII.Joint.Long.II162
open scoped Classical
variable {K L : Type} [Field K] [NormedField L]
    {l q m M J : ℕ} [hp : Fact l.Prime] [NormedAlgebra ℚ_[l] L]
    {j : K →+* L} {I : Type} {G : I → Type} {N : I → Set (K × K)}

variable [CharZero K] {t : Data l q I G} {u : Fin m → Index q G N}
    {T : Tags N G} {d : Pair l j T J}
    {C : Type} [Field C] [Algebra (ZMod l) C] [CharP C l]

theorem linear (g : Grid t j u M J) (a : Model t d) (gp : g.par = a.par)
    (r : II156.LocalRows C g.columns.dim) (rep : Represents g a gp r)
    (cop : Nat.Coprime q l) (test : NonzeroWeights C t) (k : Fin g.columns.dim)
    (h : g.columns.order (g.columns.index k).1 ≠ 0) :
    ∃ u : RatFunc C, u ≠ 0 ∧ r.coords k = MvPolynomial.C u * MvPolynomial.X k +
      MvPolynomial.aeval (R:=RatFunc C)
        (II161.keep g.columns (g.columns.index k).1 (g.columns.index k).2.val C) (r.coords k) := by
  let b := g.columns.index k
  let i := b.1
  let n := b.2.val
  let c := (g.columns.block i).1
  have nz := (test c)
  have A := wt_ne C _ _ (g.columns.pos i) (mul_ne_zero_iff.mp nz).1
  have ne : (q : RatFunc C) ≠ 0 := by
    rw [Ne,CharP.cast_eq_zero_iff (RatFunc C) l]
    exact hp.out.coprime_iff_not_dvd.mp cop.symm
  let w := (wt C (g.columns.site i) (t.A c) * (q : RatFunc C)^g.columns.order i)^(l^n)
  have nw : w ≠ 0 := pow_ne_zero _ (mul_ne_zero A (pow_ne_zero _ ne))
  refine ⟨w,nw,?_⟩
  have E : cell g.columns i n C = Xs g.columns C k := by
    unfold cell vec
    rw [WittVector.coeff_mk,dite_eq_left b.2.isLt]
    change Xs _ _ (g.columns.index.symm (g.columns.index k)) = _
    rw [Equiv.symm_apply_apply]
  have H := isolate g a gp i n C r rep b.2.isLt
  dsimp only at H
  have ke : g.columns.index.symm ⟨i,⟨n,b.2.isLt⟩⟩ = k := g.columns.index.symm_apply_apply k
  change g.columns.order i ≠ 0 at h
  rw [shortSum,farSum,ite_eq_right h,add_zero,E,ke] at H
  exact sub_eq_iff_eq_add.mp H

end CandidateII.Joint.Long.II162
end

/-! From `II162` (`Pull162`). -/
section
open II162 II105 II106 II108 II150 II151 II153 II155 II156 II161 Finset MvPolynomial II154 II159 II157 II119
namespace CandidateII.Joint.Long.II162
open scoped Classical
variable {K L : Type} [Field K] [CharZero K] [NormedField L]
    {l q m M J v w : ℕ} [hp : Fact l.Prime] [NormedAlgebra ℚ_[l] L]
    {j : K →+* L} {I : Type} {G : I → Type} {N : I → Set (K × K)}
    {t : Data l q I G} {u : Fin m → Index q G N}

variable {R : Subring K}

variable {T : Tags N G} {d : Pair l j T J} {C : Type} [Field C] [Algebra (ZMod l) C]
    {s : Columns l j G} {i : Fin s.count}

variable (g : Grid t j u M J) (a : Model t d) (gp : g.par = a.par)
    (r : LocalRows C g.columns.dim) (rep : Represents g a gp r)
    (w : Setup C q)

variable [CharP C l]
include rep in
theorem transfer (co : Coherent w.a.pos a) (cop : Nat.Coprime q l) (test : NonzeroWeights C t)
    (gen : scalarGeneric g.columns w.world) (x : Fin g.columns.dim → E C)
    (dest : ∀ P : Alg g.columns C,
      eval₂Hom (inc C) (act (II155.rf C) r (w.a.τ ∘ x)) P = 0 ↔
      eval₂Hom (inc C) (point g.columns w.world) P = 0) :
    ∀ P : Alg g.columns C, eval₂Hom (inc C) (point g.columns w.world) P = 0 →
      eval₂Hom (inc C) x P = 0 := by
  obtain ⟨W,hW⟩ := weights g.columns
  let S := baseRing g.columns (O C)
  let Y : Der g.columns → Alg g.columns C := fun k => X k.val
  refine filtered S Y (fun k => W k.val) (pull r w) _ _ (generate _ _) (stable g a gp r rep w)
    ?_ ?_ ?_ ?_
  · intro P hP z
    rw [baseInject g.columns w.world gen P hP z,map_zero]
  · intro P z
    apply w.a.τ.injective
    rw [map_zero,pullEval,fixed g a gp r rep w co,z]
  · intro P
    rw [← map_eq_zero_iff w.a.τ w.a.τ.injective,pullEval,dest]
  intro k
  obtain ⟨u,hu,E⟩ := linear g a gp r rep cop test k.val k.property
  let f := w.σ.symm.toRingHom.comp (II155.i C)
  let ok := lower g.columns (g.columns.index k.val).1 (g.columns.index k.val).2.val
  let V := S ⊔ Subring.closure (Y '' {b | W b.val < W k.val})
  have sub : S ≤ V := le_sup_left
  refine ⟨MvPolynomial.C (f u),
    MvPolynomial.map f (aeval (R:=RatFunc C)
      (keep g.columns (g.columns.index k.val).1 (g.columns.index k.val).2.val C)
        (r.coords k.val)), c_mem _ _ _,?_,?_,?_⟩
  · rw [eval₂Hom_C]
    exact (map_ne_zero _).mpr ((map_ne_zero _).mpr hu)
  · apply masked w _ ok V (fun y => sub (c_mem _ _ _))
    intro b hb
    by_cases h : g.columns.order (g.columns.index b).1 = 0
    · exact sub (x_mem _ _ _ h)
    apply (show Subring.closure (Y '' {b | W b.val < W k.val}) ≤ V from le_sup_right)
    exact Subring.subset_closure ⟨⟨b,h⟩,hW k.val b hb,rfl⟩
  · unfold pull Y
    rw [eval₂Hom_X']
    conv_lhs => rw [E,map_add,map_mul,map_C,map_X]

end CandidateII.Joint.Long.II162
end

/-! From `II162` (`Return162`). -/
section
open II162 II105 II106 II108 II150 II151 II153 II155 II156 II161 Finset MvPolynomial II154 II159 II157 II119
namespace CandidateII.Joint.Long.II162
open scoped Classical
variable {K L : Type} [Field K] [CharZero K] [NormedField L]
    {l q m M J v w : ℕ} [hp : Fact l.Prime] [NormedAlgebra ℚ_[l] L]
    {j : K →+* L} {I : Type} {G : I → Type} {N : I → Set (K × K)}
    {t : Data l q I G} {u : Fin m → Index q G N}

variable {R : Subring K}

variable {T : Tags N G} {d : Pair l j T J} {C : Type} [Field C] [Algebra (ZMod l) C]
    {s : Columns l j G} {i : Fin s.count}

variable (g : Grid t j u M J) (a : Model t d) (gp : g.par = a.par)
    (r : LocalRows C g.columns.dim) (rep : Represents g a gp r)
    (w : Setup C q) [CharP C l]
include rep in
theorem translate (co : Coherent w.a.pos a) (cop : Nat.Coprime q l) (test : NonzeroWeights C t)
    (gen : scalarGeneric g.columns w.world) :
    kernels g.columns w.world (r.sys 0) ⊆ stabilizer g.columns w.world := by
  let X := point g.columns w.world
  have H (b : ℕ) (k : Fin g.columns.dim → O C)
      (hk : (II150.step g.columns w.world (r.sys 0))^[b] k = 0) :
      ∀ P : Alg g.columns C,
        eval₂Hom (inc C) (plus g.columns X (inc C ∘ k)) P = 0 ↔
        eval₂Hom (inc C) X P = 0 := by
    induction b generalizing k with
    | zero =>
      change k = 0 at hk
      subst k
      rw [show inc C ∘ (0 : Fin g.columns.dim → O C) = 0 from funext fun _ => map_zero _,
        plus_zero]
      exact fun _ => Iff.rfl
    | succ b ih =>
      rw [Function.iterate_succ_apply] at hk
      apply reflect
      apply transfer g a gp r rep w co cop test gen
      unfold X
      rw [translateAct g a gp r rep w co]
      exact ih _ hk
  intro k hk
  obtain ⟨b,_,h⟩ := hk
  intro y hy P hP
  rw [← eval_trans]
  apply hy
  rw [eval_trans]
  exact (H b k h P).mpr hP

variable [IsAlgClosed C]
variable [Algebra.IsAlgebraic ℚ K] [IsAlgClosed K] [IsAlgClosure ℚ_[l] L]
variable [Algebra K ℂ] [Algebra.IsAlgebraic (ZMod l) C] [∀ i, Nonempty (G i)]

end CandidateII.Joint.Long.II162
end
