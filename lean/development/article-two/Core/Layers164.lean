import Core.Return162
import Core.WittConcrete
noncomputable section
namespace II164
open II150 II151 II107 MvPolynomial
variable {K L : Type} [Field K] [NormedField L]
    {l : ℕ} [hp : Fact l.Prime] [NormedAlgebra ℚ_[l] L]
    {j : K →+* L} {I : Type} {G : I → Type}
    {Ω : Type} [Field Ω] [IsAlgClosed Ω] [CharP Ω l]

theorem layers (s : Columns l j G) (pos : ∀ i, 0 < s.len i)
    (S : Set (Fin s.dim → Ω)) (zero : 0 ∈ S)
    (add : ∀ x ∈ S, ∀ y ∈ S, plus s x y ∈ S)
    (first : ∀ P : MvPolynomial (Fin s.count) Ω,
      (∀ x ∈ S, MvPolynomial.eval (fun i => (vec s x i).coeff 0) P = 0) → P = 0) :
    II150.dense S := by
  let V := W l Ω s.len
  let enc (x : Fin s.dim → Ω) : V := fun i => WittVector.truncate (s.len i) (vec s x i)
  let dec (x : V) := coord x ∘ s.index
  have de (x) : dec (enc x) = x := by
    funext a
    simp only [dec,Function.comp_apply,coord,enc,WittVector.coeff_truncate,vec,WittVector.coeff_mk,
      dite_eq_left (s.index a).2.isLt]
    exact congrArg x (s.index.symm_apply_apply a)
  have ed (x) : enc (dec x) = x := by
    funext i
    apply TruncatedWittVector.ext
    intro a
    simp only [enc,WittVector.coeff_truncate,vec,WittVector.coeff_mk,dite_eq_left a.isLt,
      dec,Function.comp_apply,Equiv.apply_symm_apply]
    rfl
  have da (x y : V) : dec (x+y) = plus s (dec x) (dec y) := by
    conv => lhs; rw [← ed x,← ed y]
    funext a
    change TruncatedWittVector.coeff (s.index a).2
      (WittVector.truncate _ (vec s (dec x) (s.index a).1) +
       WittVector.truncate _ (vec s (dec y) (s.index a).1)) = _
    rw [← map_add,WittVector.coeff_truncate]; rfl
  let H : Set V := {x | ∀ P : MvPolynomial (Fin s.dim) Ω,
    (∀ y ∈ S, eval y P = 0) → eval (dec x) P = 0}
  have sub (x) (hx : x ∈ S) : enc x ∈ H := by
    intro P hP
    rw [de]; exact hP x hx
  have z : (0 : V) ∈ H := by
    intro P hP
    have e : dec 0 = 0 := by
      funext a
      exact TruncatedWittVector.coeff_zero l _ Ω (s.index a).2
    rw [e]; exact hP _ zero
  have act (x : V) (hx : x ∈ H) (y : V) (P : MvPolynomial (Fin s.dim) Ω)
      (hp : ∀ a ∈ S, eval (dec (enc a + y)) P = 0) : eval (dec (x+y)) P = 0 := by
    have eq (b) : eval b (II162.trans s (dec y) P) = eval (plus s b (dec y)) P :=
      II162.eval_trans s (RingHom.id Ω) b (dec y) P
    rw [da,← eq]
    apply hx
    intro a ha
    rw [eq,← de a,← da]
    exact hp a ha
  have ad (x : V) (hx : x ∈ H) (y : V) (hy : y ∈ H) : x+y ∈ H := by
    intro P hP
    apply act x hx
    intro a ha
    rw [add_comm]
    apply act y hy
    intro b hb
    rw [da,de,de]
    exact hP _ (add b hb a ha)
  let N := Finset.univ.sup s.len
  have bound (i) : s.len i ≤ N := Finset.le_sup (f:=s.len) (Finset.mem_univ i)
  have neg (x : V) (hx : x ∈ H) : -x ∈ H := by
    have annih : (l^N : ℕ) • x = 0 := by
      funext i
      apply TruncatedWittVector.ext
      intro a
      have ha := a.isLt.trans_le (bound i)
      obtain ⟨u,hu⟩ := WittVector.truncate_surjective l (s.len i) Ω (x i)
      rw [Pi.smul_apply,← hu,nsmul_eq_mul,Nat.cast_pow,mul_comm,
        ← map_natCast (WittVector.truncate (s.len i)) l,← map_pow,← map_mul,WittVector.coeff_truncate,
        WittVector.mul_pow_charP_coeff_zero _ ha,Pi.zero_apply,TruncatedWittVector.coeff_zero]
    have mul (n : ℕ) : n • x ∈ H := by
      induction n with
      | zero => simpa using z
      | succ n ih => rw [succ_nsmul]; exact ad _ ih x hx
    have e : (l^N-1 : ℕ) • x = -x := by
      apply eq_neg_of_add_eq_zero_left
      rw [← succ_nsmul,Nat.sub_add_cancel (pow_pos hp.out.pos N),annih]
    rw [← e]; exact mul _
  let U : AddSubgroup V := { carrier := H, zero_mem' := z, add_mem' := fun hx hy => ad _ hx _ hy,
                             neg_mem' := fun hx => neg _ hx }
  have top : U = ⊤ := by
    apply II107.wittSubgroup pos N bound
    · intro x hx P hP
      have e := hx (rename s.index P)
      simp only [aeval_eq_eval,eval_rename] at e
      exact e fun y hy => (show y ∈ H from hy) P hP
    · intro P hP b
      have eq : P = 0 := by
        apply first
        intro x hx
        have e := hP (enc x) (sub x hx)
        have fe : II107.first pos (enc x) = fun i => (vec s x i).coeff 0 := by
          funext i; exact WittVector.coeff_truncate _ ⟨0,pos i⟩
        rw [fe,aeval_eq_eval] at e; exact e
      rw [eq,map_zero]
  intro P hP
  apply MvPolynomial.funext
  intro x
  have hx : enc x ∈ U := by rw [top]; trivial
  rw [map_zero,← de x]
  exact (show enc x ∈ H from hx) P hP
end II164
