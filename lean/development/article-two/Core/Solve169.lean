import Core.Matrix169
import Core.Group169
noncomputable section
namespace II169
open II164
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

variable (g : Grid t j u M J) (a : Model t d) (gp : g.par = a.par)
    (r : LocalRows C g.columns.dim) (rep : Represents g a gp r)
    (w : Setup C q) [CharP C l]
variable [CharP (O C) l] [IsAlgClosed C]
include rep in
theorem solveAct (cop : Nat.Coprime q l) (tests : II106.tests C t)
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
      choose X hx using fun n => solveOrbit g a gp cop tests n (target n)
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

omit [CharZero K] in
theorem plus_congr {Ω : Type} [Field Ω] (s : Columns l j G) (B : ℕ)
    (x y z : Fin s.dim → Ω) (h : ∀ k, ht s k ≤ B → x k = y k)
    (k : Fin s.dim) (hk : ht s k ≤ B) :
    plus s x z k = plus s y z k := by
  let i := (s.index k).1
  let n := (s.index k).2.val
  have E : WittVector.truncate (n+1) (vec s x i) = WittVector.truncate (n+1) (vec s y i) := by
    apply TruncatedWittVector.ext
    intro m
    have le : m.val ≤ n := Nat.le_of_lt_succ m.isLt
    have hl : m.val < s.len i := le.trans_lt (s.index k).2.isLt
    simp only [WittVector.coeff_truncate,vec,WittVector.coeff_mk,dite_eq_left hl]
    apply h
    let r := s.index.symm ⟨i,⟨m.val,hl⟩⟩
    have eq : ht s r = height s i m.val := by
      unfold ht col lev r
      rw [Equiv.apply_symm_apply]
    rw [eq]
    rcases le.eq_or_lt with e|e
    · rw [e];exact hk
    · have lo : lower s i n r := by
        unfold lower r; rw [Equiv.apply_symm_apply]; exact .inl e
      rw [← eq]
      exact (lower_height s i n r lo).le.trans hk
  let u : Fin (n+1) := ⟨n,by omega⟩
  change (vec s x i + vec s z i).coeff u.val = (vec s y i + vec s z i).coeff u.val
  rw [← WittVector.coeff_truncate,← WittVector.coeff_truncate,map_add,map_add,E]

include rep in
theorem solve (cop : Nat.Coprime q l) (tests : II106.tests C t)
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
end II169
