import CandidateII.Joint.LongDefs
import Core.KCompare166
import Core.Kernel166
import Core.Diagonal166
import Core.Coeff166
import Core.Vector166
import Core.Actual166
import Core.Connect166

/-!
# The first level of the reduced map: density of the kernels

Article II, Lemma 3.10 (`norm:density`), first part of the proof: the kernels of the iterates are dense at Witt level
zero. The hypothesis is `Long.KernelLocal`, that of the printed lemma: `a, b ≠ 0`, the logarithmic part of
(K2), and (K1) for a site compared with itself, with `e = 1` and `e'` a power of `ℓ`.

These declarations repeat declarations of the stable library, under the same names in the namespace
`CandidateII.Joint.Long`, with a weaker hypothesis. Originals:

* `Core.KCompare166`: `II166.kCompare`.
* `Core.Kernel166`: `II166.impossible`.
* `Core.Diagonal166`: `II166.diagonal`.
* `Core.Coeff166`: `II166.shape`.
* `Core.Vector166`: `II166.vector`.
* `Core.Actual166`: `II166.actual`.
* `Core.Connect166`: `II166.firstLevel`.

Difference: `Long.KernelLocal` replaces `II150.Local21`, that is (K1)-(K3). `Long.LocalChain` implies it
(`Long.LocalChain.kernel`). In `diagonal` the degree of the minimal additive polynomial is shown to be a power
of `ℓ` (`II129.powers`), since (K1) is assumed only for such exponents.
Written by a script from the stable sources. The originals follow: `II150.Local21` implies `Long.LocalChain long`
for every `long` (`Long.localChain_of_local21`), and `LongOriginals` derives the last original of each module.
-/

set_option autoImplicit false

noncomputable section

/-! From `II166` (`KCompare166`). -/
section
open II166 II106 II150
namespace CandidateII.Joint.Long.II166
variable {C Ω E : Type} [Field C] [Field Ω] [Field E]
    {l q : ℕ} [hp : Fact l.Prime] [CharP C l] [CharP Ω l]
    {I : Type} {G : I → Type} {t : Data l q I G}

theorem kCompare (w : World C Ω E) (h : KernelLocal t w) (cop : Nat.Coprime q l)
    (c : I) (m : ℕ) (hm : valid l q m) (i j M : ℕ) (hj : 1 ≤ j) (pw : ∃ k : ℕ, M = l^k) (u v : Ω) (hu : u ≠ 0) :
    let a := weightAt w m (t.A c)
    let δ := (Polynomial.X * (red C (t.A c)).derivative).eval₂ w.c (w.x^m) / a
    (q:Ω)^i * a * u = ((q:Ω)^j*a)^M * w.σ u →
    (M = 1 → ((q:Ω)^(j-1)*a)*v + (q:Ω)^(j-1)*a*
      (δ + ((j-1:ℕ):Ω) * (q:Ω)⁻¹ * (Nat.choose q 2:Ω)) = (q:Ω)^j*a*w.σ v) → False := by
  intro a δ U V
  have ha : a ≠ 0 := (h c m hm).1
  have qc : (q:C) ≠ 0 := by
    rw [Ne,CharP.cast_eq_zero_iff C l]
    exact hp.out.coprime_iff_not_dvd.mp cop.symm
  have qo : (q:Ω) ≠ 0 := by simpa using (map_ne_zero w.c).mpr qc
  let γ := (q:C)^i / ((q:C)^j)^M
  have hg : γ ≠ 0 := div_ne_zero (pow_ne_zero _ qc) (pow_ne_zero _ (pow_ne_zero _ qc))
  have eq : w.σ u/u = w.c γ * (a^1 / a^M) := by
    rw [div_eq_iff hu]
    unfold γ
    rw [map_div₀,map_pow,map_pow,map_pow,map_natCast,pow_one,div_mul_div_comm,div_mul_eq_mul_div,
      eq_div_iff (mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ qo)) (pow_ne_zero _ ha))]
    rw [mul_pow] at U
    exact (mul_comm ..).trans U.symm
  have hm1 : M = 1 := by
    obtain ⟨k,rfl⟩ := pw
    rw [(h c m hm).2.2.1 u hu γ hg k eq,pow_zero]
  specialize V hm1
  let z : ZMod l := ((j-1 : ℕ) : ZMod l) * (q:ZMod l)⁻¹ * (Nat.choose q 2:ZMod l)
  have hz : (z.val : Ω) = ((j-1:ℕ):Ω) * (q:Ω)⁻¹ * (Nat.choose q 2:Ω) := by
    let φ := ZMod.castHom (dvd_refl l) Ω
    rw [← map_natCast φ,ZMod.natCast_zmod_val]
    simp only [z,map_mul,map_natCast,map_inv₀]
  apply (h c m hm).2.2.2 ⟨z.val,z.val_lt⟩
  refine ⟨v,?_⟩
  change (q:Ω) * w.σ v - v = δ + (z.val : Ω)
  rw [hz,sub_eq_iff_eq_add]
  apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero (j-1) qo) ha)
  conv at V => rhs; rw [show (q:Ω)^j = (q:Ω)^(j-1) * q by rw [← pow_succ,Nat.sub_add_cancel hj]]
  rw [mul_add,add_comm]
  exact (by ring : (q:Ω)^(j-1)*a*(q*w.σ v) = (q:Ω)^(j-1)*q*a*w.σ v).trans V.symm

end CandidateII.Joint.Long.II166
end

/-! From `II166` (`Kernel166`). -/
section
open II166 Polynomial Finset II106 II150
namespace CandidateII.Joint.Long.II166
open scoped Classical
variable {Ω : Type} [Field Ω] {l : ℕ} [hp : Fact l.Prime] [CharP Ω l]

variable {C E : Type} [Field C] [Field E] [CharP C l] {q : ℕ}
    {I : Type} {G : I → Type} {t : Data l q I G}
    (w : World C Ω E) (c : I) (m : ℕ)

variable [Infinite Ω]
theorem impossible (h : KernelLocal t w) (cop : Nat.Coprime q l) (hm : valid l q m)
    {A B : ℕ → ℕ → Ω} (s : Shape w c m t A B)
    {n : ℕ} (hn : 1 ≤ n) (P : Fin (n+1) → Polynomial Ω) (M : ℕ)
    (mon : (P (Fin.last n)).Monic) (deg : (P (Fin.last n)).natDegree = M) (pw : ∃ k : ℕ, M = l^k)
    (eq : ∀ y, ∑ i, (P i).eval (linearized l A B (n+1) y i) =
      (A n n)^M * ∑ i, ((P i).map w.σ.toRingHom).eval (y i))
    (nz : ∃ i, (P i).coeff 1 ≠ 0) : False := by
  let u (i : Fin (n+1)) := (P i).coeff 1
  obtain ⟨i,hi,e⟩ := largest A (fun i k lt => (s.tri i k lt).1) u nz
  have H := linearTerms A B P w.σ _ eq
  let k : Fin (n+1) := ⟨n-1,by omega⟩
  apply kCompare w h cop c m hm i n M hn pw (u i) (u k) hi
  · rw [← s.diag,← s.diag]
    exact e.symm.trans (H i)
  · intro hm'
    have one : u (Fin.last n) = 1 := by
      unfold u
      rw [← hm',← deg]
      exact mon
    have D := (previous hn A (fun i k lt => (s.tri i k lt).1) u one).symm.trans (H k)
    rw [hm',pow_one,s.diag,s.diag,s.sub n hn] at D
    exact D

end CandidateII.Joint.Long.II166
end

/-! From `II166` (`Diagonal166`). -/
section
open II166 II106 II150
namespace CandidateII.Joint.Long.II166
variable {Ω C E : Type} [Field Ω] [Field C] [Field E] [IsAlgClosed Ω]
    {l q : ℕ} [hp : Fact l.Prime] [CharP C l] [CharP Ω l]
    {I : Type} {G : I → Type} {t : Data l q I G}
    (w : World C Ω E) (c : I) (m : ℕ)

theorem diagonal (h : KernelLocal t w) (cop : Nat.Coprime q l) (hm : valid l q m)
    {A B : ℕ → ℕ → Ω} (s : Shape w c m t A B) (j : ℕ) :
    KDense (fun x : Fin (j+1) → Ω => chain l A B (j+1) (w.σ ∘ x)) := by
  have ha (n : ℕ) : A n n ≠ 0 := by
    rw [s.diag]
    refine mul_ne_zero (pow_ne_zero _ ?_) (h c m hm).1
    rw [Ne,CharP.cast_eq_zero_iff Ω l]
    exact hp.out.coprime_iff_not_dvd.mp cop.symm
  induction j with
  | zero => exact scalar w.σ A B (ha 0) s.start
  | succ j ih =>
    let n := j+1
    have hn : 1 ≤ n := Nat.succ_pos _
    let F := tower l w.σ A B (n+1)
    have pr := proj w.σ A B n s.tri (ha n) (s.rest n hn) ih
    intro P van
    by_contra nz
    obtain ⟨R,M,add,_,mon,deg,_,eq,lin⟩ :=
      minimum l (Fin.last n) (nilpotents F) pr ⟨P,nz,van⟩ w.σ (linearized l A B (n+1))
        (poly A B) (stable F) (A n n) (ha n) (lastAxis A B n s.tri (s.rest n hn))
    have pw : ∃ k : ℕ, M = l^k := II129.powers l (R (Fin.last n)) (add _)
      (deg ▸ Polynomial.natDegree_mem_support_of_nonzero mon.ne_zero)
    exact impossible w c m h cop hm s hn R M mon deg pw eq lin

end CandidateII.Joint.Long.II166
end

/-! From `II166` (`Coeff166`). -/
section
open II166 II106 II150
namespace CandidateII.Joint.Long.II166
variable {Ω : Type} [Field Ω]

private theorem triC (q : ℕ) (H : ℕ → Ω) (n k : ℕ) (h : n < k) : coef q H n k = 0 := by
  apply Finset.sum_eq_zero
  intro e _
  have := Finset.HasAntidiagonal.mem_antidiagonal.mp e.property
  exact ite_eq_right (by omega)

variable {C E : Type} [Field C] [Field E]
    {l q : ℕ} [hp : Fact l.Prime] [CharP Ω l]
    {I : Type} {G : I → Type} {t : Data l q I G}
    (w : World C Ω E) (c : I) (m : ℕ)

theorem shape (h : KernelLocal t w) (cop : Nat.Coprime q l) (hm : valid l q m)
    {HA HB : ℕ → Ω} (ha : HA 0 = weightAt w m (t.A c))
    (hd : HA 1 = (Polynomial.X * (red C (t.A c)).derivative).eval₂ w.c (w.x^m))
    (hb : HB 0 = weightAt w m (t.B c)) : Shape w c m t (coef q HA) (coef (q*l) HB) := by
  refine ⟨fun i k hk => ⟨triC _ _ _ _ hk,triC _ _ _ _ hk⟩,?_,?_,?_,?_⟩
  · intro n; rw [diagC,ha]
  · rw [diagC,pow_zero,one_mul,hb]; exact (h c m hm).2.1
  · intro n hn
    rw [diagC,Nat.cast_mul,CharP.cast_eq_zero Ω l,mul_zero,zero_pow (by omega),zero_mul]
  · rintro (_|n) hn
    · omega
    simp only [Nat.succ_sub_one,subC,ha,hd,delta]
    have hq : (q:Ω) ≠ 0 := by
      rw [Ne,CharP.cast_eq_zero_iff Ω l]
      exact hp.out.coprime_iff_not_dvd.mp cop.symm
    have hw := (h c m hm).1
    cases n with
    | zero => simp; field_simp
    | succ n => rw [Nat.succ_sub_one,pow_succ]; field_simp; ring

end CandidateII.Joint.Long.II166
end

/-! From `II166` (`Vector166`). -/
section
open II166 II106 II150 MvPolynomial Finset
namespace CandidateII.Joint.Long.II166
variable {Ω C E : Type} [Field Ω] [Field C] [Field E] [IsAlgClosed Ω]
    {l q : ℕ} [hp : Fact l.Prime] [CharP C l] [CharP Ω l]
    {I : Type} {G : I → Type} {t : Data l q I G}
    {v J : ℕ}

private def rows {α : Type} (f : (α → Ω) → α → Ω)
    (x : Fin v × α → Ω) (z : Fin v × α) := f (fun k => x (z.1,k)) z.2

private theorem productDense {α : Type} (f : (α → Ω) → α → Ω)
    (hf : KDense f) (zero : f 0 = 0) : KDense (rows (v:=v) f) := by
  classical
  intro P van
  have it (n : ℕ) (x : Fin v × α → Ω) (z : Fin v × α) :
      (rows f)^[n] x z = f^[n] (fun k => x (z.1,k)) z.2 := by
    induction n generalizing z with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
      simp only [rows] at *
      simp only [ih]
  have claim (S : Finset (Fin v)) (x : Fin v × α → Ω)
      (hx : ∀ i ∉ S, ∃ n : ℕ, 0 < n ∧ f^[n] (fun k => x (i,k)) = 0) : eval x P = 0 := by
    induction S using Finset.induction_on generalizing x with
    | empty =>
      choose n hn he using fun i => hx i (by simp)
      let N := univ.sup n + 1
      apply van x
      refine ⟨N,Nat.succ_pos _,?_⟩
      funext z
      rw [it]
      have h : n z.1 ≤ N := (le_sup (f:=n) (mem_univ z.1)).trans (Nat.le_succ _)
      conv => lhs; rw [← Nat.sub_add_cancel h,Function.iterate_add_apply,he,Function.iterate_fixed zero]
      rfl
    | @insert a S ha ih =>
      let Q (u : α → Ω) (z : Fin v × α) := if z.1 = a then u z.2 else x z
      have eq : Q (fun k => x (a,k)) = x := by
        funext z
        simp only [Q]
        split
        · rename_i h; rw [← h]
        · rfl
      rw [← eq]
      refine hf.pull Q ?_ P ?_ (fun k => x (a,k))
      · intro z
        by_cases e : z.1 = a
        · exact ⟨X z.2,by simp [Q,e]⟩
        exact ⟨MvPolynomial.C (x z),by simp [Q,e]⟩
      intro u hu
      apply ih
      intro i hi
      by_cases h : i = a
      · simpa [Q,h] using hu
      simpa [Q,h] using hx i (by simp [hi,h])
  apply MvPolynomial.funext
  intro x
  rw [map_zero]
  exact claim univ x (by simp)

private def mix {α : Type} (M : Matrix (Fin v) (Fin v) Ω) (x : Fin v × α → Ω)
    (z : Fin v × α) := ∑ b, M z.1 b * x (b,z.2)

omit [IsAlgClosed Ω] in
private theorem inter (σ : Ω ≃+* Ω) (A B : ℕ → ℕ → Ω)
    (M U : Matrix (Fin v) (Fin v) Ω)
    (tw : ∀ i j, (∑ k, M i k*U k j)=(M i j)^l) (fix : ∀ i j, σ (M i j)=M i j)
    (x : Fin v × Fin (J+1) → Ω) :
    mix M (vectorMap l σ A B U J x) =
    rows (fun y => chain l A B (J+1) (σ ∘ y)) (mix M x) := by
  funext z
  simp only [mix,vectorMap,rows,chain,Function.comp_apply,map_sum,map_mul,fix,sum_pow_char,
    mul_pow,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  simp only [mul_add,sum_add_distrib]
  congr 1
  · apply sum_congr rfl; intros; ring
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro b _
  rw [← tw,sum_mul,mul_sum]
  apply sum_congr rfl; intros; ring

omit [IsAlgClosed Ω] in
private theorem mixUndo {α : Type} (P Q : Matrix (Fin v) (Fin v) Ω) (e : P*Q = 1)
    (x : Fin v × α → Ω) : mix P (mix Q x) = x := by
  funext z
  change P.mulVec (Q.mulVec (fun i => x (i,z.2))) z.1 = x z
  rw [Matrix.mulVec_mulVec,e,Matrix.one_mulVec]

private theorem ontoChain (σ : Ω ≃+* Ω) (A B : ℕ → ℕ → Ω) (J : ℕ)
    (ha : ∀ i, A i i ≠ 0) (tri : ∀ i k, i < k → A i k = 0 ∧ B i k = 0) :
    Function.Surjective (fun y : Fin (J+1) → Ω => chain l A B (J+1) (σ ∘ y)) := by
  let f (y : Fin (J+1) → Ω) := chain l A B (J+1) (σ ∘ y)
  have dep (i : Fin (J+1)) (x y : Fin (J+1) → Ω) (eq : x i = y i)
      (h : ∀ k, k.val < i.val → x k = y k) : f x i = f y i := by
    apply Finset.sum_congr rfl
    intro k _
    rcases lt_trichotomy k.val i.val with lt|e|gt
    · simp [Function.comp,h k lt]
    · have he := Fin.ext e
      subst k
      simp [Function.comp,eq]
    simp [(tri _ _ gt).1,(tri _ _ gt).2]
  have sur (i : Fin (J+1)) (x : Fin (J+1) → Ω) :
      Function.Surjective (fun a => f (Function.update x i a) i) := by
    intro y
    let r := ∑ k ∈ univ.erase i, (A i k * σ (x k) + B i k * σ (x k)^l)
    have ex : ∃ t, A i i*t + B i i*t^l = y-r := by
      by_cases h : B i i = 0
      · exact ⟨(y-r)/A i i,by rw [h,zero_mul,add_zero,mul_div_cancel₀ _ (ha _)]⟩
      obtain ⟨S,hS,e⟩ := II164.linearized (l:=l) _ _ (ha i) h (y-r)
      obtain ⟨t,ht⟩ := Finset.card_pos.mp (show 0 < S.card by rw [hS]; exact hp.out.pos)
      exact ⟨t,(e t).mp ht⟩
    obtain ⟨t,ht⟩ := ex
    refine ⟨σ.symm t,?_⟩
    simp only [f,chain,Function.comp_apply]
    rw [← add_sum_erase _ _ (mem_univ i),Function.update_self,RingEquiv.apply_symm_apply,ht]
    refine Eq.trans ?_ (sub_add_cancel y r)
    congr 1
    apply Finset.sum_congr rfl
    intro k hk
    rw [Function.update_of_ne (mem_erase.mp hk).1]
  intro y
  obtain ⟨z,_,hz⟩ := II164.triangular Fin.val (X:=fun _ : Fin (J+1) => Ω) f dep sur 0 y 0 (by simp)
  exact ⟨z,hz⟩

theorem vector (w : World C Ω E) (c : I) (m : ℕ) (h : KernelLocal t w)
    (cop : Nat.Coprime q l) (hm : valid l q m) {A B : ℕ → ℕ → Ω}
    (s : Shape w c m t A B) (J : ℕ) {v : ℕ} (M U : Matrix (Fin v) (Fin v) Ω)
    (inv : IsUnit M) (tw : ∀ i j, (∑ k, M i k*U k j)=(M i j)^l)
    (fix : ∀ i j, w.σ (M i j)=M i j) :
    KDense (vectorMap l w.σ A B U J) ∧ Function.Surjective (vectorMap l w.σ A B U J) := by
  let f (y : Fin (J+1) → Ω) := chain l A B (J+1) (w.σ ∘ y)
  let F := vectorMap l w.σ A B U J
  have ha (n : ℕ) : A n n ≠ 0 := by
    rw [s.diag]
    refine mul_ne_zero (pow_ne_zero _ ?_) (h c m hm).1
    rw [Ne,CharP.cast_eq_zero_iff Ω l]
    exact hp.out.coprime_iff_not_dvd.mp cop.symm
  have hf : KDense f := diagonal w c m h cop hm s J
  have zero : f 0 = 0 := by funext i; simp [f,chain,hp.out.ne_zero]
  have det := (Matrix.isUnit_iff_isUnit_det _).mp inv
  have left := mixUndo (α:=Fin (J+1)) M⁻¹ M (Matrix.nonsing_inv_mul _ det)
  have right := mixUndo (α:=Fin (J+1)) M M⁻¹ (Matrix.mul_nonsing_inv _ det)
  have step (x : Fin v × Fin (J+1) → Ω) : F (mix M⁻¹ x) = mix M⁻¹ (rows f x) := by
    have e : mix M (F (mix M⁻¹ x)) = rows f (mix M (mix M⁻¹ x)) := inter _ _ _ _ _ tw fix _
    rw [right] at e
    exact (left _).symm.trans (congrArg (mix M⁻¹) e)
  constructor
  · intro P van
    apply MvPolynomial.funext
    intro x
    rw [map_zero,← left x]
    refine (productDense (v:=v) f hf zero).pull (mix M⁻¹) ?_ P ?_ (mix M x)
    · intro z
      exact ⟨∑ b, MvPolynomial.C (M⁻¹ z.1 b) * X (b,z.2),by simp [mix]⟩
    rintro y ⟨n,hn,hy⟩
    have it (k : ℕ) : F^[k] (mix M⁻¹ y) = mix M⁻¹ ((rows f)^[k] y) := by
      induction k with
      | zero => rfl
      | succ k ih => rw [Function.iterate_succ_apply',Function.iterate_succ_apply' (f:=rows f),ih,step]
    apply van
    refine ⟨n,hn,(it n).trans ?_⟩
    rw [hy]
    funext z
    simp [mix]
  intro y
  choose x hx using fun i => ontoChain (l:=l) w.σ A B J ha s.tri (fun k => mix M y (i,k))
  let z (p : Fin v × Fin (J+1)) := x p.1 p.2
  have e : rows f z = mix M y := funext fun p => congrFun (hx p.1) p.2
  exact ⟨mix M⁻¹ z,(step z).trans ((congrArg (mix M⁻¹) e).trans (left y))⟩

end CandidateII.Joint.Long.II166
end

/-! From `II166` (`Actual166`). -/
section
open II166 II106 II150 II154 II155 II159
namespace CandidateII.Joint.Long.II166
variable {K L : Type} [Field K] [CharZero K] [NormedField L]
    {l q J : ℕ} [hp : Fact l.Prime] [NormedAlgebra ℚ_[l] L]
    {j : K →+* L} {I : Type} {G : I → Type} {N : I → Set (K × K)}
    {T : Tags N G} {C : Type} [Field C] [Algebra (ZMod l) C]
    (t : Data l q I G) (d : Pair l j T J) (w : Setup C q) (c : I) (m : ℕ)

variable [CharP (O C) l]
variable [CharP C l] [IsAlgClosed C]
theorem actual (h : KernelLocal t w.world) (cop : Nat.Coprime q l) (hm : valid l q m) :
    KDense (localMap t d w c m) ∧ Function.Surjective (localMap t d w c m) := by
  have sh : Shape w.world c m t (coef q (atOrder w m (t.A c)))
      (coef (q*l) (atOrder w m (t.B c))) := by
    apply shape w.world c m h cop hm <;> simp only [atOrder,partStart,partSlope,weightAt]
  obtain ⟨η,_,inv,tw⟩ := II164.moore (l:=l) d.P d.p d.p0 d.unit (redCoeffs l j C)
  let M := Matrix.of fun a b : Fin d.P.natDegree => w.world.c (η a ^ (l^b.val))
  have inv' : IsUnit M := inv.map w.world.c.mapMatrix
  have tw' (a b) : ∑ r, M a r * Matrix.of (U d w) r b = (M a b)^l := by
    simpa only [M,U,Matrix.of_apply,map_sum,map_mul,map_pow] using congrArg w.world.c (tw a b)
  exact vector w.world c m h cop hm sh J M (Matrix.of (U d w)) inv' tw'
    (fun _ _ => w.world.fix _)

end CandidateII.Joint.Long.II166
end

/-! From `II166` (`Connect166`). -/
section
open II166 II105 II106 II108 II150 II151 II153 II155 II156 II161 Finset MvPolynomial II164 II154 II159 II162 II157 II119
namespace CandidateII.Joint.Long.II166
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
theorem firstLevel (loc : KernelLocal t w.world) (cop : Nat.Coprime q l) :
    II150.dense {y | ∃ n : ℕ, 0 < n ∧ (bottom g r w)^[n] y = 0} := by
  apply reindex (slot g a gp) (bottom g r w)
  let F : (Base g d × Axis d → O C) →+ (Base g d × Axis d → O C) :=
    AddMonoidHom.mk' (fun x => bottom g r w (x ∘ (slot g a gp).symm) ∘ slot g a gp) (by
      intro x y
      rw [show (x+y) ∘ (slot g a gp).symm = x ∘ (slot g a gp).symm + y ∘ (slot g a gp).symm
          from rfl,bottomAdd g a gp r rep w]
      rfl)
  let D (b : Base g d) : (Axis d → O C) →+ (Axis d → O C) :=
    AddMonoidHom.mk' (localMap t d w b.1.1.val.1 b.1.2.val)
      (localAdd t d w b.1.1.val.1 b.1.2.val)
  have H (b : Base g d) := actual t d w b.1.1.val.1 b.1.2.val loc cop
    (g.validSite b.1.1 b.1.2)
  exact blocks F D (fun b => b.2.val) (fun b x low => connect g a gp r rep w x b low)
    (fun b => (H b).2) (fun b => (H b).1)

end CandidateII.Joint.Long.II166
end
