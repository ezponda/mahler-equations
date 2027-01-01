import Core.Pack211
import Core.Main117
noncomputable section
namespace II211
open II115 (atIx inside)
open II111 II112 II114 Finset NumberField MvPolynomial Real
open scoped NumberField Classical
variable {E : Type} [Field E] [NumberField E] {n t u D P V : ℕ}

theorem anti (y : Rect t D) : (antidiagonal (ix y)).card ≤ D^t := by
  let z : II115.Rect t D := fun i => ⟨y.val i,(small _ i).trans_lt (mem.mp y.property)⟩
  exact II116.anti z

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

theorem absorb {C c ρ ε K H : ℝ} (hk : 1 ≤ K) (_hn : 1 ≤ n) (_hρ : 0 ≤ ρ)
    (hH : 0 ≤ H) (hC : c+1 ≤ C) (hρn : ρ ≤ n) (hε : 2*K+2+n+(D:ℝ)*t ≤ ε*H)
    {G : ℕ} (hg : H = (G:ℝ)*n) :
    K*(n*(exp (ρ*G)*exp (c*H))+(D:ℝ)^t*(exp n*(K*exp (C*H)))) ≤ exp ((C+ε)*H) := by
  have kn : 0 ≤ K := by linarith
  have a : K ≤ exp K := by linarith [add_one_le_exp K]
  have b : (n:ℝ) ≤ exp n := by linarith [add_one_le_exp (n:ℝ)]
  have l : ρ*(G:ℝ) ≤ H := by rw [hg,mul_comm ρ];gcongr
  have f : (D:ℝ)^t ≤ exp (D*t:ℝ) := by
    rw [mul_comm,exp_nat_mul];exact pow_le_pow_left₀ (by positivity)
      (by linarith [add_one_le_exp (D:ℝ)]) _
  let M := exp ((C+ε)*H-1)
  have v : K*(n*(exp (ρ*G)*exp (c*H))) ≤ M := by
    refine (mul_le_mul a (mul_le_mul_of_nonneg_right b (by positivity : 0 ≤ exp (ρ*G)*exp (c*H)))
      (by positivity) (by positivity)).trans ?_
    unfold M
    simp only [← exp_add,exp_le_exp]
    linarith [l,mul_le_mul_of_nonneg_right hC hH,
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
theorem scale (α : E) (ρ C : ℝ) (hr : 0 < ρ) (hc : 1 < C)
    (u A : ℕ) (hu : 0 < u) (ap : 1 ≤ A)
    (large : 2*(Module.finrank ℚ E:ℝ)*C < A*ρ) :
    ∃ (K ε : ℝ), 1 ≤ K ∧ 0 < ε ∧
    ∀ (t G n : ℕ) (W : MvPolynomial (Fin t) (𝓞 E)), 1 ≤ n → ρ ≤ n → 0 < G →
    (∃ (r : E) (p : Fin n → 𝓞 E), r ≠ 0 ∧ (∀ j, (p j:E) = r*(α^G)^j.val) ∧
      ∀ j (τ : E →+* ℂ), ‖τ (p j:E)‖ ≤ exp ((C-1)*(G*n:ℕ))) →
    W ≠ 0 → W.totalDegree = u → (∀ m (τ : E →+* ℂ), ‖τ (W.coeff m:E)‖ ≤ exp n) →
    let D := A*(t+1)*u+1
    2*K+2+n+(D:ℝ)*t ≤ ε*((G:ℝ)*n) →
    ∃ Q : MvPolynomial (Option (Fin t)) E,
      MvPolynomial.map (algebraMap (𝓞 E) E) W ∣ specialize (α^G) Q ∧ Q ≠ 0 ∧
      Q.support.card ≤ (simplex t D).card*n ∧ Q.degreeOf none ≤ n ∧
      (∀ m ∈ Q.support, wt m < D) ∧
      ∀ m ∈ Q.support, ∃ z : ℤ, Q.coeff m = (z:E) ∧ |(z:ℝ)| ≤ exp (ρ*G) := by
  let c := C-1
  obtain ⟨k,hk,h⟩ := upper E
  obtain ⟨l,hl,g⟩ := lower E
  let K := max k l
  let e : ℝ := Module.finrank ℚ E
  have ep : 0 < e := by unfold e;exact_mod_cast (Module.finrank_pos (R:=ℚ) (M:=E))
  have cp : 0 ≤ C := by linarith
  let ε := ρ/4/e
  have pe : 0 < ε := by unfold ε;positivity
  have room : e*C < A*(ρ-e*(ε+ε)) := by
    unfold ε
    rw [mul_add e,mul_div_cancel₀ _ ep.ne']
    change 2*e*C < A*ρ at large
    linarith
  have kp : 1 ≤ K := hk.trans (le_max_left _ _)
  refine ⟨K,ε,kp,pe,?_⟩
  intro t G n W hn rn hg pow hw deg w D slack
  let H := (G:ℝ)*n
  have pos : 0 < H := by unfold H;positivity
  let P := ⌊exp (ρ*G)⌋₊
  let V := ⌊exp (C*H)⌋₊
  let N := ⌊exp ((C+ε)*H)⌋₊
  have hd : u < D := Nat.lt_succ_of_le (Nat.le_mul_of_pos_left u (by positivity))
  have : Nonempty (Rect t D) := ⟨⟨0,mem.mpr (by simp [mass]; omega)⟩⟩
  have loss : A*(Fintype.card (Rect t D)-Fintype.card (Rect t (D-u))) ≤ Fintype.card (Rect t D) := by
    simpa [Rect,D] using II211.loss t u A hu ap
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
  obtain ⟨z,p,hz,hp,b⟩ := pow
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
      refine le.trans (le_trans ?_ (absorb (c:=c) (G:=G) (D:=D) (t:=t) kp hn hr.le pos.le (by unfold c; linarith) rn slack rfl))
      exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right pp (exp_pos _).le) (Nat.cast_nonneg n)) le_rfl) kn
    have ii : (coord E x i).natAbs ≤ N := Nat.le_floor (by simpa using hi)
    simpa using (Nat.cast_le (α:=ℝ)).mpr ii
  obtain ⟨Q,dv,nz,sz,dx,dg,sh⟩ := boxed (u:=u) (D:=D) (P:=P) (V:=V) E p W (α^G) z hz hp hw deg hd N bound (recard cards)
  refine ⟨Q,dv,nz,sz,dx,dg,fun m hm => ?_⟩
  obtain ⟨v,hv,le⟩ := sh m hm
  exact ⟨v,hv,le.trans (Nat.floor_le (exp_pos _).le)⟩
open Filter
def width (c : ℝ) (k : ℕ) := ⌈exp ((c+1)*k)⌉₊

theorem lemma42 (α : E) (b : ℕ) (hb : b ≠ 0) (int : IsIntegral ℤ ((b:E)*α))
    (ρ C c : ℝ) (hr : 0 < ρ) (hc : 1 < C) (h1 : 0 < c)
    (u A q : ℕ) (hu : 0 < u) (hq : 2 ≤ q)
    (large : 2*(Module.finrank ℚ E:ℝ)*C < A*ρ)
    (t : ℕ → ℕ) (ht : ∃ p : Polynomial ℝ, ∀ᶠ k in atTop, (t k:ℝ) ≤ p.eval (k:ℝ))
    (bound : ∀ᶠ k : ℕ in atTop, ∀ j : Fin (width c k), ∀ τ : E →+* ℂ,
      ‖τ ((b:E)^(q^k*width c k)*(α^(q^k))^j.val)‖ ≤ exp ((C-1)*((q^k*width c k:ℕ):ℝ))) :
    ∀ᶠ k : ℕ in atTop, ∀ W : MvPolynomial (Fin (t k)) (𝓞 E),
      W ≠ 0 → W.totalDegree = u →
      (∀ m (τ : E →+* ℂ), ‖τ (W.coeff m:E)‖ ≤ exp (exp (c*k))) →
      ∃ Q : MvPolynomial (Option (Fin (t k))) E,
        MvPolynomial.map (algebraMap (𝓞 E) E) W ∣ specialize (α^(q^k)) Q ∧ Q ≠ 0 ∧
        Q.degreeOf none ≤ width c k ∧
        (∀ m ∈ Q.support, wt m ≤ A*(t k+1)*u) ∧
        ∀ m ∈ Q.support, ∃ z : ℤ, Q.coeff m = (z:E) ∧ |(z:ℝ)| ≤ exp (ρ*(q^k:ℕ)) := by
  have ap : 1 ≤ A := by
    by_contra! h
    rw [show A = 0 by omega,Nat.cast_zero,zero_mul] at large
    exact (not_lt.mpr (by positivity)) large
  obtain ⟨K,ε,hk,he,s⟩ := scale α ρ C hr hc u A hu ap large
  obtain ⟨_,_,sz⟩ := II117.sizes (A:=A+1) (u:=u) hq (R:=1) le_rfl t ht hk he
  filter_upwards [sz,bound,eventually_ge_atTop ⌈ρ⌉₊] with k slack hbnd kr
  intro W nz deg h
  let G := q^k
  let n := width c k
  let H := G*n
  have ek : exp ((c+1)*k) ≤ n := Nat.le_ceil _
  have kp := Nat.cast_nonneg (α:=ℝ) k
  have hn : (1:ℝ) ≤ n := (one_le_exp (by positivity)).trans ek
  have rn : ρ ≤ n := by
    have rr := (Nat.le_ceil ρ).trans (Nat.cast_le (α:=ℝ) |>.mpr kr)
    linarith [add_one_le_exp ((c+1)*k),mul_nonneg h1.le kp]
  have pay : 2*K+2+n+((A*(t k+1)*u+1:ℕ):ℝ)*t k ≤ ε*((G:ℝ)*n) := by
    have h := slack.1
    simp only [one_pow,Nat.cast_one,mul_one] at h
    have d : A*(t k+1)*u+1 ≤ (A+1)*(t k+1)*u := by nlinarith
    have a := mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr d) (Nat.cast_nonneg (t k))
    have f := mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α:=ℝ) n)
    have big : 0 ≤ 2*K+2+(((A+1)*(t k+1)*u:ℕ):ℝ)*t k := by positivity
    unfold G
    linarith [le_mul_of_one_le_right big hn]
  have ok (j : Fin n) : IsIntegral ℤ ((b:E)^H*(α^G)^j.val) := by
    have a := ((isIntegral_natCast (R:=ℤ) (B:=E) b).pow (H-G*j.val)).mul (int.pow (G*j.val))
    rw [mul_pow,← mul_assoc,← pow_add,Nat.sub_add_cancel (Nat.mul_le_mul_left G j.isLt.le),pow_mul α] at a
    exact a
  obtain ⟨Q,dv,ne,_,dx,wt,co⟩ := s (t k) G n W (by exact_mod_cast hn) rn
    (by unfold G; positivity) ⟨(b:E)^H,fun j => ⟨_,ok j⟩,pow_ne_zero _ (by exact_mod_cast hb),
      fun j => rfl,hbnd⟩ nz deg (fun m τ => (h m τ).trans (exp_le_exp.mpr
      ((exp_le_exp.mpr (by linarith : c*k ≤ (c+1)*k)).trans ek))) pay
  exact ⟨Q,dv,ne,dx,fun m hm => Nat.le_of_lt_succ (wt m hm),co⟩
end II211
