import Core.Diagonal166
import Core.Chain159
noncomputable section
namespace II166
open II106 II150
variable {Ω : Type} [Field Ω]

def coef (q : ℕ) (H : ℕ → Ω) (n k : ℕ) :=
  ∑ e : ↥(Finset.antidiagonal n), if k ≤ e.val.2 then H e.val.1 * (II159.bin q e.val.2 k : Ω) else 0

private theorem triC (q : ℕ) (H : ℕ → Ω) (n k : ℕ) (h : n < k) : coef q H n k = 0 := by
  apply Finset.sum_eq_zero
  intro e _
  have := Finset.mem_antidiagonal.mp e.property
  exact ite_eq_right (by omega)

theorem diagC (q : ℕ) (H : ℕ → Ω) (n : ℕ) : coef q H n n = (q : Ω)^n * H 0 := by
  let a : ↥(Finset.antidiagonal n) := ⟨(0,n),by simp⟩
  unfold coef
  rw [Finset.sum_eq_single a]
  · simp [a,II159.diag,mul_comm]
  · intro e _ he
    have := Finset.mem_antidiagonal.mp e.property
    apply ite_eq_right
    intro h
    apply he
    apply Subtype.ext
    apply Prod.ext <;> dsimp only [a] <;> omega
  · simp

theorem subC (q : ℕ) (H : ℕ → Ω) (n : ℕ) :
    coef q H (n+1) n = H 0 * (n * (q:Ω)^(n-1) * (q.choose 2:Ω)) + H 1 * (q:Ω)^n := by
  let a : ↥(Finset.antidiagonal (n+1)) := ⟨(0,n+1),by simp⟩
  let b : ↥(Finset.antidiagonal (n+1)) := ⟨(1,n),by simp [add_comm]⟩
  unfold coef
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a),Finset.sum_eq_single b]
  · simp [a,b,II159.diag,II159.subdiag]
  · intro e he hb
    have ha := (Finset.mem_erase.mp he).1
    have := Finset.mem_antidiagonal.mp e.property
    apply ite_eq_right
    intro h
    by_cases hz : e.val.1 = 0
    · apply ha; apply Subtype.ext; apply Prod.ext <;> dsimp only [a] <;> omega
    · apply hb; apply Subtype.ext; apply Prod.ext <;> dsimp only [b] <;> omega
  · simp [a,b]

variable {C E : Type} [Field C] [Field E]
    {l q : ℕ} [hp : Fact l.Prime] [CharP Ω l]
    {I : Type} {G : I → Type} {t : Data l q I G}
    (w : World C Ω E) (c : I) (m : ℕ)

theorem shape (h : Local21 t w) (cop : Nat.Coprime q l) (hm : valid l q m)
    {HA HB : ℕ → Ω} (ha : HA 0 = weightAt w m (t.A c))
    (hd : HA 1 = (Polynomial.X * (red C (t.A c)).derivative).eval₂ w.c (w.x^m))
    (hb : HB 0 = weightAt w m (t.B c)) : Shape w c m t (coef q HA) (coef (q*l) HB) := by
  refine ⟨fun i k hk => ⟨triC _ _ _ _ hk,triC _ _ _ _ hk⟩,?_,?_,?_,?_⟩
  · intro n; rw [diagC,ha]
  · rw [diagC,pow_zero,one_mul,hb]; exact (h.2.1 c m hm).2.1
  · intro n hn
    rw [diagC,Nat.cast_mul,CharP.cast_eq_zero Ω l,mul_zero,zero_pow (by omega),zero_mul]
  · rintro (_|n) hn
    · omega
    simp only [Nat.succ_sub_one,subC,ha,hd,delta]
    have hq : (q:Ω) ≠ 0 := by
      rw [Ne,CharP.cast_eq_zero_iff Ω l]
      exact hp.out.coprime_iff_not_dvd.mp cop.symm
    have hw := (h.2.1 c m hm).1
    cases n with
    | zero => simp; field_simp
    | succ n => rw [Nat.succ_sub_one,pow_succ]; field_simp; ring
end II166
