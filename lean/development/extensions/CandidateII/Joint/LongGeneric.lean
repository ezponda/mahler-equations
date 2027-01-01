import CandidateII.Joint.LongLift
import Core.Change169
import Core.Top169
import Core.Group169
import Core.Solve169
import Core.Lift169
import Core.Advance169
import Core.Return169
import Core.Local209

/-!
# Proposition 3.5 and Lemma 3.9 under the longer test

These declarations repeat declarations of the stable library, under the same names in the namespace
`CandidateII.Joint.Long`, with a weaker hypothesis. Originals:

* `Core.Change169`: `II169.start`.
* `Core.Top169`: `II169.weight_ne`.
* `Core.Group169`: `II169.firstDense`.
* `Core.Solve169`: `II169.solveAct`, `II169.solve`.
* `Core.Lift169`: `II169.pureLift`.
* `Core.Advance169`: `II169.pure`.
* `Core.Return169`: `II169.generic`.
* `Core.Local209`: `II209.generic`.

Difference: `Long.LocalChain long` (see `LongDefs`) replaces `II150.Local21`, and `Long.NonzeroWeights` replaces
`II106.tests`. The parameter `long` says that a chain has more than one position. The
arguments are unchanged; the declarations are repeated because they call those of `LongZero` and `LongLift`.
Written by a script from the stable sources. The originals follow: `II150.Local21` implies `Long.LocalChain long`
for every `long` (`Long.localChain_of_local21`), and `LongOriginals` derives the last original of each module.
-/

set_option autoImplicit false

noncomputable section

/-! From `II169` (`Change169`). -/
section
open II169 II105 II106 II108 II150 II151 II153 II155 II156 II161 Finset MvPolynomial II164 II166 II168 II154 II159 II162 II157 II119
namespace CandidateII.Joint.Long.II169
open scoped Classical
variable {K L : Type} [Field K] [CharZero K] [NormedField L]
    {l q m M J v w : ℕ} [hp : Fact l.Prime] [NormedAlgebra ℚ_[l] L]
    {j : K →+* L} {I : Type} {G : I → Type} {N : I → Set (K × K)}
    {t : Data l q I G} {u : Fin m → Index q G N}

variable {R : Subring K}

variable {T : Tags N G} {d : Pair l j T J} {C : Type} [Field C] [Algebra (ZMod l) C]
    {s : Columns l j G} {i : Fin s.count}

variable (g : Grid t j u M J) (a : Model t d) (gp : g.par = a.par)

omit [Algebra (ZMod l) C] in
private theorem basis {J' : Type} (e : J' → Key g) (inj : Function.Injective e)
    (cl : ∀ i v, ∃ k, e k = move g a gp (e i) v)
    (B D : ℕ → Mat d (O C)) (inv : ∀ n, B n * D n = 1)
    (w : Setup C q) (y : Key g → E C)
    (h : Function.Injective (eval₂Hom w.world.inc (y ∘ e))) :
    Function.Injective (eval₂Hom w.world.inc
      (changeV g a gp (fun n => (B n).map w.world.inc) y ∘ e)) := by
  choose p hp using cl
  let Q (i : J') : MvPolynomial J' (O C) :=
    ∑ v, MvPolynomial.C (B (lev g.columns (e i)) (idx g a gp (e i)) v) * X (p i v)
  let F := eval₂Hom MvPolynomial.C Q
  have E' {A : Type} [CommRing A] (φ : O C →+* A) (z : Key g → A) (R : MvPolynomial J' (O C)) :
      eval₂Hom φ (z ∘ e) (F R) =
      eval₂Hom φ (changeV g a gp (fun n => (B n).map φ) z ∘ e) R := by
    unfold F
    rw [map_eval₂Hom]
    have ec : (eval₂Hom φ (z ∘ e)).comp MvPolynomial.C = φ := by ext; simp
    rw [ec]
    congr 2
    funext i
    simp [Q,changeV,hp]
  intro U V he
  rw [← E',← E'] at he
  have H := h he
  let φ := (MvPolynomial.C : O C →+* MvPolynomial J' (O C))
  let X' := Function.extend e (X : J' → MvPolynomial J' (O C)) (0 : Key g → MvPolynomial J' (O C))
  let z := changeV g a gp (fun n => (D n).map φ) X'
  have ei (n) : (B n).map φ * (D n).map φ = 1 := by
    have hh := congrArg φ.mapMatrix (inv n)
    rw [map_mul,map_one] at hh
    exact hh
  have eq := congrArg (eval₂Hom φ (z ∘ e)) H
  have em : X' ∘ e = X := funext fun i => inj.extend_apply _ _ i
  rw [E',E',show changeV g a gp (fun n => (B n).map φ) z = X' from
    II169.inverse g a gp _ _ ei _,em] at eq
  have ed : eval₂Hom φ (X : J' → MvPolynomial J' (O C)) = RingHom.id _ :=
    MvPolynomial.ringHom_ext (by intro a; simp [φ]) (by intro i; simp)
  rwa [ed] at eq

theorem start (r : LocalRows C g.columns.dim) (rep : Represents g a gp r)
    (w : Setup C q) [CharP C l] [CharP (O C) l] [IsAlgClosed C] [Algebra.IsAlgebraic (ZMod l) C]
    (f : Frame d w) (loc : LocalChain (1 < d.Q.natDegree) t w.world) (cop : Nat.Coprime q l) (co : Coherent w.a.pos a) :
    Function.Injective (eval₂Hom w.world.inc (fun k : {k // II168.level0 g.columns k} =>
      blend g a gp f (point g.columns w.world) k.val.val)) := by
  apply basis g a gp (fun k : {k // II168.level0 g.columns k} => k.val.val)
    (Subtype.val_injective.comp Subtype.val_injective) _ f.B f.D f.inv w (point g.columns w.world)
    (II168.genericLayerZero g a gp r rep w loc cop co)
  intro k v
  exact ⟨⟨⟨_,(order_move g a gp k.val.val v).trans k.val.property⟩,
    (lev_move g a gp k.val.val v).trans k.property⟩,rfl⟩

end CandidateII.Joint.Long.II169
end

/-! From `II169` (`Top169`). -/
section
open II169 II105 II106 II108 II150 II151 II153 II155 II156 II161 Finset MvPolynomial II164 II166 II168 II154 II159 II162 II157 II119
namespace CandidateII.Joint.Long.II169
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

omit [CharZero K] [Algebra (ZMod l) C] [CharP C l] in
theorem weight_ne (test : NonzeroWeights C t) (k : Key g) :
    weight g w t.A k ≠ 0 ∧ weight g w t.B k ≠ 0 := by
  let i := col g.columns k
  have nz := (test (g.columns.block i).1)
  constructor
  · exact pow_ne_zero _ ((map_ne_zero (II155.i C)).mpr
      (wt_ne C _ _ (g.columns.pos i) (mul_ne_zero_iff.mp nz).1))
  · exact pow_ne_zero _ ((map_ne_zero (II155.i C)).mpr
      (wt_ne C _ _ (g.columns.pos i) (mul_ne_zero_iff.mp nz).2))

variable (f : Frame d w) [CharP (O C) l]

end CandidateII.Joint.Long.II169
end

/-! From `II169` (`Group169`). -/
section
open II169 II150 II151 II153 II164 MvPolynomial II105 II106 II108 II154 II155 II156 II157 II159 II161 II162
namespace CandidateII.Joint.Long.II169
variable {K L : Type} [Field K] [NormedField L]
    {l : ℕ} [hp : Fact l.Prime] [NormedAlgebra ℚ_[l] L]
    {j : K →+* L} {I : Type} {G : I → Type}
    {Ω : Type} [Field Ω] (s : Columns l j G)

variable [CharZero K] {q m M J : ℕ} {N : I → Set (K × K)}
    {t : Data l q I G} {u : Fin m → Index q G N}
    {T : Tags N G} {d : Pair l j T J} {C : Type} [Field C] [Algebra (ZMod l) C]
    (g : Grid t j u M J) (a : Model t d) (gp : g.par = a.par)
    (r : LocalRows C g.columns.dim) (rep : Represents g a gp r)
    (w : Setup C q) [CharP C l]

theorem firstDense [IsAlgClosed C] [CharP (O C) l]
    (loc : LocalChain (1 < d.Q.natDegree) t w.world) (cop : Nat.Coprime q l) (tests : NonzeroWeights C t) :
    ∀ P : MvPolynomial (Fin g.columns.count) (O C),
      (∀ n, ∀ x ∈ II168.level (hom g a gp r rep w) n, eval (first g.columns x) P = 0) →
      P = 0 := by
  intro P van
  apply II166.firstLevel g a gp r rep w loc.kernel cop P
  rintro y ⟨n,_,hy⟩
  obtain ⟨z,hz,e⟩ := II164.liftKernel _ _ _ rfl (II164.liftBottom g a gp r rep w cop tests) n y hy
  have sem : Function.Semiconj (enc g.columns) (advance g.columns r w) (hom g a gp r rep w) := by
    intro x
    change _ = enc g.columns (advance g.columns r w (dec g.columns (enc g.columns x)))
    rw [dec_enc]
  have H := van n (enc g.columns z) (by
    change (hom g a gp r rep w)^[n] (enc g.columns z) = 0
    rw [← sem.iterate_right n z,e,enc_zero])
  have eq : first g.columns (enc g.columns z) = project g z := by
    funext i
    change (vec g.columns (dec g.columns (enc g.columns z)) i).coeff 0 = _
    rw [dec_enc]
    simp [project,vec,(g.layout i).2.1]
  rwa [eq,hz] at H

end CandidateII.Joint.Long.II169
end

/-! From `II169` (`Solve169`). -/
section
open II169 II164 II105 II106 II108 II150 II151 II153 II155 II156 II161 Finset MvPolynomial II154 II159 II162 II157 II119
namespace CandidateII.Joint.Long.II169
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
theorem solveAct (cop : Nat.Coprime q l) (tests : NonzeroWeights C t)
    (B : ℕ) (x y : Fin g.columns.dim → O C)
    (h : ∀ k, ht g.columns k ≤ B → act (II155.i C) r x k = y k) :
    ∃ z, (∀ k, ht g.columns k ≤ B → z k = x k) ∧ act (II155.i C) r z = y := by
  let s := g.columns
  let ht (k : Fin s.dim) := height s (s.index k).1 (s.index k).2.val
  let F := act (II155.i C) r
  have H (b : ℕ) : ∃ z, (∀ k, ht k ≤ B → z k = x k) ∧
      ∀ k, ht k ≤ B ∨ ht k < b → F z k = y k := by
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
      choose X hx using fun n => II164.solveOrbit g a gp cop tests n (target n)
      let update (i : Fin s.count) (n : ℕ) := B < height s i n ∧ height s i n = b
      let z' (k : Fin s.dim) := if update (s.index k).1 (s.index k).2.val
        then X (s.index k).2.val (s.index k).1 else z k
      have same (k : Fin s.dim) (e : ht k ≤ B ∨ ht k < b) : z' k = z k := by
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
          diag g a gp i n (fun v => (vec s z' (shift g a gp i v)).coeff n) :=
        diagonal g a gp r rep i n hn z'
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
        exact (diagonal g a gp r rep i n hn z).symm
  obtain ⟨z,hz,hf⟩ := H (s.dim+1)
  refine ⟨z,hz,funext fun k => hf k (.inr ?_)⟩
  exact Nat.lt_succ_of_le (by simpa [ht,height] using
    (Finset.card_filter_le (univ : Finset (Fin s.dim))
      (lower s (s.index k).1 (s.index k).2.val)))

include rep in
theorem solve (cop : Nat.Coprime q l) (tests : NonzeroWeights C t)
    (B : ℕ) (x y : Key g → O C)
    (h : ∀ k, ht g.columns k ≤ B → advance g.columns r w x k = y k) :
    ∃ z, (∀ k, ht g.columns k ≤ B → z k = x k) ∧ advance g.columns r w z = y := by
  let s := g.columns
  let A := act (II155.i C) r
  have E : A (w.world.σ ∘ x) = plus s (advance s r w x) (A 0) := by
    funext k
    rw [← pack_coeff s (A (w.world.σ ∘ x)) k,← pack_coeff s (plus s _ _) k,pack_add]
    congr 1
    change _ = pack s (coords s (vec s (phi w.world (r.sys 0) (w.world.σ ∘ x)) -
      vec s (phi w.world (r.sys 0) 0))) _ + _
    rw [phiAct,phiAct,pack,pack,truncCoords,Pi.sub_apply,map_sub,pack,sub_add_cancel]
  have e (k) (hk : ht s k ≤ B) : A (w.world.σ ∘ x) k = plus s y (A 0) k := by
    rw [E]
    exact plus_congr s B _ _ _ h k hk
  obtain ⟨z,hz,eq⟩ := solveAct g a gp r rep cop tests B _ _ e
  refine ⟨w.world.σ.symm ∘ z,?_,untranslate g r w y _ ?_⟩
  · intro k hk
    rw [Function.comp_apply,hz k hk,Function.comp_apply,RingEquiv.symm_apply_apply]
  · rwa [show w.world.σ ∘ (w.world.σ.symm ∘ z) = z by ext; simp]

end CandidateII.Joint.Long.II169
end

/-! From `II169` (`Lift169`). -/
section
open II169 II106 II150 II153 II154 II155 II156 II159 II164
namespace CandidateII.Joint.Long.II169
open scoped Classical
variable {K L : Type} [Field K] [CharZero K] [NormedField L]
    {l q m M J : ℕ} [hp : Fact l.Prime] [NormedAlgebra ℚ_[l] L]
    {j : K →+* L} {I : Type} {G : I → Type} {N : I → Set (K × K)}
    {t : Data l q I G} {u : Fin m → Index q G N}
    {T : Tags N G} {d : Pair l j T J} {C : Type} [Field C] [Algebra (ZMod l) C]
    (g : Grid t j u M J) (a : Model t d) (gp : g.par = a.par)
    (r : LocalRows C g.columns.dim) (rep : Represents g a gp r)
    (w : Setup C q) [CharP C l] [CharP (O C) l] [IsAlgClosed C]
    (f : Frame d w) (k : Key g)
    (cop : Nat.Coprime q l) (tests : NonzeroWeights C t) (A B : O C)
    (diag : ∀ i : Key g, ht g.columns i = ht g.columns k → ∃ A B : O C,
      ∀ x : Key g → O C, (∀ j, ht g.columns j < ht g.columns k → x j=0) →
      mix g a gp f (advance g.columns r w x) i =
        A * w.σ (mix g a gp f x i) + B * (w.σ (mix g a gp f x i))^l)
    (lead : ∀ x : Key g → O C, (∀ j, ht g.columns j < ht g.columns k → x j=0) →
      mix g a gp f (advance g.columns r w x) k =
        A * w.σ (mix g a gp f x k) + B * (w.σ (mix g a gp f x k))^l)
    (low : ∀ x : Key g → O C, (∀ j, ht g.columns j < ht g.columns k → x j=0) →
      ∀ j, ht g.columns j < ht g.columns k → advance g.columns r w x j=0)

omit [Algebra (ZMod l) C] [CharP C l] [CharP (O C) l] [IsAlgClosed C] in
private theorem preserve (D : ℕ → Mat d (O C)) (x y : Key g → O C)
    (i : Key g) (e : ∀ j, ht g.columns j = ht g.columns i → x j = y j) :
    changeV g a gp D x i = changeV g a gp D y i := by
  apply Finset.sum_congr rfl
  intro v _
  rw [e _ (ht_move g a gp i v)]

include rep cop tests diag lead low in
private theorem liftAux (x : Key g → O C)
    (hx : ∀ i : Key g, ht g.columns i ≤ ht g.columns k → i ≠ k → mix g a gp f x i = 0)
    (y : O C) (hy : A*w.σ y + B*(w.σ y)^l = mix g a gp f x k) :
    ∃ z, advance g.columns r w z = x ∧
      ∀ i : Key g, ht g.columns i ≤ ht g.columns k → mix g a gp f z i = (Pi.single k y : Key g → O C) i := by
  let U : Key g → O C := Pi.single k y
  let z := unmix g a gp f U
  have ez : mix g a gp f z = U := redo g a gp f U
  have hz (i) (hi : ht g.columns i < ht g.columns k) : z i = 0 := by
    change changeV g a gp f.D U i = 0
    apply Finset.sum_eq_zero
    intro v _
    have ne : move g a gp i v ≠ k := fun he => hi.ne ((ht_move g a gp i v).symm.trans (congrArg _ he))
    simp [U,ne]
  have eq (i : Key g) (hi : ht g.columns i ≤ ht g.columns k) :
      mix g a gp f (advance g.columns r w z) i = mix g a gp f x i := by
    by_cases h : i = k
    · subst i; rw [lead z hz,ez]; simpa [U] using hy
    rw [hx i hi h]
    rcases hi.lt_or_eq with lt|eq
    · unfold mix changeV
      apply Finset.sum_eq_zero
      intro v _
      rw [low z hz _ ((ht_move g a gp i v).trans_lt lt),mul_zero]
    obtain ⟨a',b',e⟩ := diag i eq
    rw [e z hz,ez]
    simp [U,h,hp.out.ne_zero]
  have pre (i) (hi : ht g.columns i ≤ ht g.columns k) : advance g.columns r w z i = x i := by
    have e : unmix g a gp f (mix g a gp f (advance g.columns r w z)) i =
        unmix g a gp f (mix g a gp f x) i :=
      preserve g a gp f.D _ _ i (fun j hj => eq j (hj.le.trans hi))
    rwa [undo,undo] at e
  obtain ⟨t,ht,et⟩ := solve g a gp r rep w cop tests _ z x pre
  refine ⟨t,et,fun i hi => ?_⟩
  exact (preserve g a gp f.B _ _ i (fun j hj => ht j (hj.le.trans hi))).trans (congrFun ez i)

include rep cop tests diag lead low in
theorem pureLift (x : band g a gp f k) (y : O C)
    (hy : A*w.σ y + B*(w.σ y)^l = readOut g a gp f k x) :
    ∃ z : band g a gp f k, readOut g a gp f k z = y ∧
      hom g a gp r rep w z.val = x.val := by
  obtain ⟨z,hz,eq⟩ := liftAux g a gp r rep w f k cop tests A B diag lead low
    (dec g.columns x.val) x.property y hy
  have mem : enc g.columns z ∈ band g a gp f k := by
    rw [mem_band,dec_enc]
    intro i hi h
    rw [eq i hi,Pi.single_eq_of_ne h]
  refine ⟨⟨_,mem⟩,?_,?_⟩
  · change mix g a gp f (dec g.columns (enc g.columns z)) k = _
    rw [dec_enc,eq k le_rfl]
    simp
  change enc g.columns (advance g.columns r w (dec g.columns (enc g.columns z))) = _
  rw [dec_enc,hz,enc_dec]

end CandidateII.Joint.Long.II169
end

/-! From `II169` (`Advance169`). -/
section
open II169 II151 II162 II161 II106 II150 II153 II154 II155 II156 II159 II164
namespace CandidateII.Joint.Long.II169
open scoped Classical
variable {K L : Type} [Field K] [CharZero K] [NormedField L]
    {l q m M J : ℕ} [hp : Fact l.Prime] [NormedAlgebra ℚ_[l] L]
    {j : K →+* L} {I : Type} {G : I → Type} {N : I → Set (K × K)}
    {t : Data l q I G} {u : Fin m → Index q G N}
    {T : Tags N G} {d : Pair l j T J} {C : Type} [Field C] [Algebra (ZMod l) C]
    (g : Grid t j u M J) (a : Model t d) (gp : g.par = a.par)
    (r : LocalRows C g.columns.dim) (rep : Represents g a gp r)
    (w : Setup C q) [CharP C l] [CharP (O C) l] [IsAlgClosed C]
    (f : Frame d w) (k : Key g)

include rep in
theorem pure (hk : g.columns.order (col g.columns k) = 0)
    (cop : Nat.Coprime q l) (tests : NonzeroWeights C t)
    (x : band g a gp f k) (y : O C)
    (hy : weight g w t.A k*w.σ y + weight g w t.B k*(w.σ y)^l = readOut g a gp f k x) :
    ∃ z : band g a gp f k, readOut g a gp f k z = y ∧
      hom g a gp r rep w z.val = x.val := by
  apply pureLift g a gp r rep w f k cop tests _ _ _ (leadAdvance g a gp r rep w f k hk)
    (lowAdvance g a gp r rep w k) x y hy
  intro i hi
  exact ⟨_,_,fun x hx => leadAdvance g a gp r rep w f i ((tie _ i k hi).2.trans hk)
    x (fun j hj => hx j (hj.trans_eq hi))⟩

end CandidateII.Joint.Long.II169
end

/-! From `II169` (`Return169`). -/
section
open II169 II105 II106 II108 II150 II151 II153 II155 II156 II161 Finset MvPolynomial II164 II166 II168 II154 II159 II162 II157 II119
namespace CandidateII.Joint.Long.II169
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

variable [IsAlgClosed C] [Algebra.IsAlgebraic (ZMod l) C]
set_option maxHeartbeats 1500000
attribute [-instance] Subtype.preorder Subtype.partialOrder Subtype.instLE Subtype.instLT in
include rep in
theorem generic [CharP (O C) l] (loc : LocalChain (1 < d.Q.natDegree) t w.world) (cop : Nat.Coprime q l)
    (test : NonzeroWeights C t) (co : Coherent w.a.pos a) : scalarGeneric g.columns w.world := by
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

variable [Algebra.IsAlgebraic ℚ K] [IsAlgClosed K] [IsAlgClosure ℚ_[l] L]
variable [Algebra K ℂ] [∀ i, Nonempty (G i)]

end CandidateII.Joint.Long.II169
end

/-! From `II209` (`Local209`). -/
section
open II209 II105 II106 II108 II150 II151 II153 II155 II156 II161 Finset MvPolynomial II164 II166 II168 II154 II159 II162 II157 II119
namespace CandidateII.Joint.Long.II209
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

variable [IsAlgClosed C] [Algebra.IsAlgebraic (ZMod l) C]

include rep in
theorem generic (loc : LocalChain (1 < d.Q.natDegree) t w.world) (cop : Nat.Coprime q l)
    (co : Coherent w.a.pos a) :
    scalarGeneric g.columns w.world ∧
      Function.Injective (eval₂Hom w.world.inc (point g.columns w.world)) := by
  let : CharP (O C) l := (CharP.charP_iff_prime_eq_zero hp.out).mpr (by
    rw [← map_natCast w.world.c,CharP.cast_eq_zero,map_zero])
  have test := reverseTests t w loc cop
  have gen := II169.generic g a gp r rep w loc cop test co
  refine ⟨gen, (injective_iff_map_eq_zero _).mpr ?_⟩
  have den := II164.liftDensity g a gp r rep w cop test (II166.firstLevel g a gp r rep w loc.kernel cop)
  have st := II162.translate g a gp r rep w co cop test gen
  have full : dense (stabilizer g.columns w.world) := fun P h => den P (fun z hz => h z (st hz))
  intro P van
  have eq : MvPolynomial.map w.world.inc P = 0 := by
    apply MvPolynomial.funext
    intro y
    rw [map_zero,← eval₂_eq_eval_map]
    exact denseLocus g.columns w.world full y P van
  exact MvPolynomial.map_injective (f:=w.world.inc) w.world.inc.injective (eq.trans (map_zero _).symm)

end CandidateII.Joint.Long.II209
end
