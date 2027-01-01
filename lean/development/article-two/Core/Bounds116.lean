import Core.Pack115
noncomputable section
namespace II116
open II111 II112 II114 II115 Finset NumberField MvPolynomial Real
open scoped NumberField Classical
variable {E : Type} [Field E] [NumberField E] {n t u D P V : ℕ}

theorem powers (α : E) : ∃ c : ℝ, 1 ≤ c ∧ ∀ G n : ℕ,
    ∃ (r : E) (p : Fin n → 𝓞 E), r ≠ 0 ∧ (∀ j, (p j:E) = r*(α^G)^j.val) ∧
    ∀ j (τ : E →+* ℂ), ‖τ (p j:E)‖ ≤ exp (c*(G*n:ℕ)) := by
  obtain ⟨M,b,hm,hb,h,i⟩ := II108.scalar α
  have mp : (1:ℝ) ≤ M := by exact_mod_cast hm
  have bp : (1:ℝ) ≤ b := by exact_mod_cast hb
  refine ⟨b*M,one_le_mul_of_one_le_of_one_le bp mp,fun G n => ?_⟩
  let H := G*n
  let r := (b:E)^H
  have le (j : Fin n) : G*j.val ≤ H := Nat.mul_le_mul_left G j.isLt.le
  have int (j : Fin n) : IsIntegral ℤ (r*(α^G)^j.val) := by
    have e := ((isIntegral_natCast (R:=ℤ) (B:=E) b).pow (H-G*j.val)).mul (i.pow (G*j.val))
    rw [mul_pow,← mul_assoc,← pow_add,Nat.sub_add_cancel (le j),pow_mul α] at e
    exact e
  refine ⟨r,fun j => ⟨_,int j⟩,pow_ne_zero _ (by exact_mod_cast (show b ≠ 0 by omega)),fun j => rfl,?_⟩
  intro j τ
  change ‖τ ((b:E)^H*(α^G)^j.val)‖ ≤ exp ((b:ℝ)*M*H)
  rw [map_mul,map_pow,map_natCast,map_pow,map_pow,norm_mul,norm_pow,Complex.norm_natCast,
    ← pow_mul,norm_pow,mul_comm _ (H:ℝ),exp_nat_mul]
  have z : ‖τ α‖^(G*j.val) ≤ (M:ℝ)^H :=
    (pow_le_pow_left₀ (norm_nonneg _) (h τ) _).trans (pow_le_pow_right₀ mp (le j))
  refine (mul_le_mul_of_nonneg_left z (by positivity : 0 ≤ (b:ℝ)^H)).trans ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ (by positivity) (by linarith [add_one_le_exp ((b:ℝ)*M)]) _

theorem anti (y : Rect t D) : (antidiagonal (ix y)).card ≤ D^t := by
  let S := antidiagonal (ix y)
  have he (z : S) : z.val.1+z.val.2 = ix y := mem_antidiagonal.mp z.property
  have h (z : S) (i : Fin t) : z.val.1 i < D := by
    have e : z.val.1 i + z.val.2 i = (y i).val := DFunLike.congr_fun (he z) i
    omega
  let f : S → Rect t D := fun z i => ⟨_,h z i⟩
  have inj : Function.Injective f := by
    intro x z eq
    have g : x.val.1 = z.val.1 := by ext i;exact congrArg Fin.val (congrFun eq i)
    have a := (he x).trans (he z).symm
    rw [g] at a
    exact Subtype.ext (Prod.ext g (add_left_cancel a))
  simpa [Rect,S,Fintype.card_fun] using Fintype.card_le_of_injective f inj

theorem imageBound {B M L : ℝ} (hb : 0 ≤ B) (hm : 0 ≤ M) (hl : 0 ≤ L)
    (p : Fin n → 𝓞 E) (W : MvPolynomial (Fin t) (𝓞 E))
    (h : ∀ j (τ : E →+* ℂ), ‖τ (p j:E)‖ ≤ B)
    (w : ∀ m (τ : E →+* ℂ), ‖τ (W.coeff m:E)‖ ≤ M)
    (l : ∀ b : Idx E → Fin (V+1), ∀ τ : E →+* ℂ, ‖τ (digit E b:E)‖ ≤ L)
    (a : Pair E t D u n P V) (y : Rect t D) :
    house ((imagePoly E p W a).coeff (ix y):E) ≤ n*(P*B)+(D:ℝ)^t*(M*L) := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro τ
  let ψ := τ.comp (algebraMap (𝓞 E) E)
  change ‖ψ ((imagePoly E p W a).coeff (ix y))‖ ≤ _
  rw [imagePoly,coeff_sub,map_sub]
  apply (norm_sub_le _ _).trans
  apply add_le_add
  · rw [left,atIx ix_inj,map_sum]
    refine (norm_sum_le _ _).trans ((sum_le_sum (g:=fun _ => (P:ℝ)*B) ?_).trans_eq (by simp))
    intro j _
    rw [map_mul,map_natCast,norm_mul,Complex.norm_natCast]
    exact mul_le_mul (by exact_mod_cast Nat.le_of_lt_succ (a.1 y j).isLt) (h j τ)
      (norm_nonneg _) (by positivity)
  · rw [coeff_mul,map_sum]
    refine (norm_sum_le _ _).trans ((sum_le_sum (g:=fun _ => M*L) ?_).trans ?_)
    · intro z _
      rw [map_mul,norm_mul]
      refine mul_le_mul (w _ τ) ?_ (norm_nonneg _) hm
      by_cases e : z.2 ∈ (right E a.2).support
      · obtain ⟨i,hi⟩ := inside e
        rw [← hi,right,atIx ix_inj]
        exact l _ τ
      · rw [notMem_support_iff.mp e,map_zero,norm_zero];exact hl
    · rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast anti y) (by positivity)
theorem absorb {C c ρ ε K H : ℝ} (hk : 1 ≤ K) (hn : 1 ≤ n) (hρ : 0 ≤ ρ)
    (hH : 0 ≤ H) (hC : c+ρ ≤ C) (hε : 2*K+2+n+(D:ℝ)*t ≤ ε*H)
    {G : ℕ} (hg : H = (G:ℝ)*n) :
    K*(n*(exp (ρ*G)*exp (c*H))+(D:ℝ)^t*(exp n*(K*exp (C*H)))) ≤ exp ((C+ε)*H) := by
  have kn : 0 ≤ K := by linarith
  have a : K ≤ exp K := by linarith [add_one_le_exp K]
  have b : (n:ℝ) ≤ exp n := by linarith [add_one_le_exp (n:ℝ)]
  have l : (G:ℝ) ≤ H := by rw [hg];exact le_mul_of_one_le_right (by positivity) (by exact_mod_cast hn)
  have f : (D:ℝ)^t ≤ exp (D*t:ℝ) := by
    rw [mul_comm,exp_nat_mul];exact pow_le_pow_left₀ (by positivity)
      (by linarith [add_one_le_exp (D:ℝ)]) _
  let M := exp ((C+ε)*H-1)
  have v : K*(n*(exp (ρ*G)*exp (c*H))) ≤ M := by
    refine (mul_le_mul a (mul_le_mul_of_nonneg_right b (by positivity : 0 ≤ exp (ρ*G)*exp (c*H)))
      (by positivity) (by positivity)).trans ?_
    unfold M
    simp only [← exp_add,exp_le_exp]
    linarith [mul_le_mul_of_nonneg_left l hρ,mul_le_mul_of_nonneg_right hC hH,
      show 0 ≤ (D:ℝ)*t by positivity]
  have w : K*((D:ℝ)^t*(exp n*(K*exp (C*H)))) ≤ M := by
    refine (mul_le_mul a (mul_le_mul f (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right a (exp_pos (C*H)).le) (exp_pos n).le)
      (by positivity) (by positivity)) (by positivity) (by positivity)).trans ?_
    unfold M
    simp only [← exp_add,exp_le_exp]
    linarith
  rw [mul_add]
  refine (add_le_add v w).trans ?_
  rw [← two_mul]
  have two : 2 ≤ exp 1 := by linarith [add_one_le_exp 1]
  exact (mul_le_mul_of_nonneg_right two (exp_pos _).le).trans_eq (by rw [← exp_add];ring_nf)
theorem recard {X : Type} {a b : Fintype X} {m : ℕ} (h : m < @Fintype.card X a) :
    m < @Fintype.card X b := by rw [Subsingleton.elim b a]; exact h
set_option maxHeartbeats 450000 in
theorem scale (α : E) (ρ : ℝ) (hr : 0 < ρ) (u : ℕ) (hu : 0 < u) :
    ∃ (A : ℕ) (K ε : ℝ), 2 ≤ A ∧ 1 ≤ K ∧ 0 < ε ∧
    ∀ (t G n : ℕ) (W : MvPolynomial (Fin t) (𝓞 E)), 1 ≤ n → 0 < G →
    W ≠ 0 → W.totalDegree = u → (∀ m (τ : E →+* ℂ), ‖τ (W.coeff m:E)‖ ≤ exp n) →
    let D := A*(t+1)*u
    2*K+2+n+(D:ℝ)*t ≤ ε*((G:ℝ)*n) →
    ∃ Q : MvPolynomial (Option (Fin t)) E,
      MvPolynomial.map (algebraMap (𝓞 E) E) W ∣ specialize (α^G) Q ∧ Q ≠ 0 ∧
      Q.support.card ≤ D^t*n ∧ Q.degreeOf none ≤ n ∧
      (∀ m ∈ Q.support, wt m ≤ t*D) ∧
      ∀ m ∈ Q.support, ∃ z : ℤ, Q.coeff m = (z:E) ∧ |(z:ℝ)| ≤ exp (ρ*G) := by
  obtain ⟨c,hc,pow⟩ := powers α
  obtain ⟨k,hk,h⟩ := upper E
  obtain ⟨l,hl,g⟩ := lower E
  let K := max k l
  let e : ℝ := Module.finrank ℚ E
  have ep : 0 < e := by unfold e;exact_mod_cast (Module.finrank_pos (R:=ℚ) (M:=E))
  let C := c+ρ
  have cp : 0 ≤ C := by unfold C;linarith
  let ε := ρ/4/e
  have pe : 0 < ε := by unfold ε;positivity
  have r : 0 < ρ-e*(ε+ε) := by unfold ε;rw [mul_add,mul_div_cancel₀ _ ep.ne'];linarith
  obtain ⟨A,hA⟩ := exists_nat_gt (max 1 (e*C/(ρ-e*(ε+ε))))
  have aa : 1 < (A:ℝ) := (le_max_left _ _).trans_lt hA
  have ap : 2 ≤ A := by exact_mod_cast (show 1 < A by exact_mod_cast aa)
  have room := (div_lt_iff₀ r).mp ((le_max_right _ _).trans_lt hA)
  have kp : 1 ≤ K := hk.trans (le_max_left _ _)
  refine ⟨A,K,ε,ap,kp,pe,?_⟩
  intro t G n W hn hg hw deg w D slack
  let H := (G:ℝ)*n
  have pos : 0 < H := by unfold H;positivity
  let P := ⌊exp (ρ*G)⌋₊
  let V := ⌊exp (C*H)⌋₊
  let N := ⌊exp ((C+ε)*H)⌋₊
  have hd : u < D := by
    exact lt_mul_of_one_lt_left hu (show 1 < A*(t+1) by nlinarith)
  haveI : NeZero D := ⟨by omega⟩
  have loss : A*(Fintype.card (Rect t D)-Fintype.card (Rect t (D-u))) ≤ Fintype.card (Rect t D) := by
    simpa [Rect,Fintype.card_fun,D] using rectLoss u t A hu (by omega)
  have floor (v : ℝ) : v ≤ log (⌊exp v⌋₊+1:ℝ) :=
    (le_log_iff_exp_le (by positivity)).mpr (Nat.lt_floor_add_one _).le
  have pay : ρ*H ≤ n*log (P+1:ℝ) := by
    unfold H;linarith [mul_le_mul_of_nonneg_left (floor (ρ*G)) (Nat.cast_nonneg (α:=ℝ) n)]
  have out : log (2*N+1:ℝ) ≤ (C+(ε+ε))*H := by
    apply (log_le_iff_le_exp (by positivity)).mpr
    have m : (N:ℝ) ≤ exp ((C+ε)*H) := Nat.floor_le (exp_pos _).le
    have s : 2 ≤ ε*H := by unfold H;linarith [show 0 ≤ (D:ℝ)*t by positivity]
    have b : 3 ≤ exp (ε*H) := by linarith [add_one_le_exp (ε*H)]
    rw [show (C+(ε+ε))*H = ε*H + (C+ε)*H by ring,exp_add]
    linarith [mul_le_mul_of_nonneg_right b (exp_pos ((C+ε)*H)).le,
      one_le_exp (show 0 ≤ (C+ε)*H by positivity)]
  obtain ⟨z,p,hz,hp,b⟩ := pow G n
  have cards := count E n P V N A H C ρ (ε+ε) loss pay (floor _) out (by omega) pos cp room
  have bound (a : Pair E t D u n P V) (y : Rect t D) (i : Idx E) :
      |((coord E ((imagePoly E p W a).coeff (ix y)) i:ℤ):ℝ)| ≤ N := by
    let x := (imagePoly E p W a).coeff (ix y)
    have vp : (V:ℝ) ≤ exp (C*H) := Nat.floor_le (exp_pos _).le
    have pp : (P:ℝ) ≤ exp (ρ*G) := Nat.floor_le (exp_pos _).le
    have l' (v : Idx E → Fin (V+1)) (τ : E →+* ℂ) : ‖τ (digit E v:E)‖ ≤ K*exp (C*H) :=
      (g V v τ).trans (mul_le_mul (le_max_right _ _) vp (by positivity) (by linarith))
    have b' : ∀ j (τ : E →+* ℂ), ‖τ (p j:E)‖ ≤ exp (c*H) := by simpa [H] using b
    have kn : 0 ≤ K := by linarith
    have im := imageBound (exp_pos _).le (exp_pos _).le (by positivity) p W b' w l' a y
    have le := (h x i).trans (mul_le_mul (show k ≤ K from le_max_left _ _) im (house_nonneg _) kn)
    have hi : |((coord E x i:ℤ):ℝ)| ≤ exp ((C+ε)*H) := by
      refine le.trans (le_trans ?_ (absorb (c:=c) (G:=G) (D:=D) (t:=t) kp hn hr.le pos.le (le_refl C) slack rfl))
      exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right pp (exp_pos _).le) (Nat.cast_nonneg n)) le_rfl) kn
    have ii : (coord E x i).natAbs ≤ N := Nat.le_floor (by simpa using hi)
    simpa using (Nat.cast_le (α:=ℝ)).mpr ii
  obtain ⟨Q,dv,nz,sz,dx,dg,sh⟩ := boxed (u:=u) (D:=D) (P:=P) (V:=V) E p W (α^G) z hz hp hw deg hd N bound (recard cards)
  refine ⟨Q,dv,nz,sz,dx,dg,fun m hm => ?_⟩
  obtain ⟨v,hv,le⟩ := sh m hm
  exact ⟨v,hv,le.trans (Nat.floor_le (exp_pos _).le)⟩
