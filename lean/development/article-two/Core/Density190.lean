import Core.Locus189
import Core.Connect166
noncomputable section
namespace II190
open II106 II150 II166 Polynomial Finset
open scoped Classical
variable {C Ω E : Type} [Field C] [Field Ω] [Field E]
    {l q : ℕ} [hp : Fact l.Prime] [CharP C l] [CharP Ω l]
    {I : Type} {G : I → Type} {t : Data l q I G}
structure Site (w : World C Ω E) (t : Data l q I G) (c : I) (m : ℕ) : Prop where
  nz : weightAt w m (t.A c) ≠ 0
  sep : ∀ u : Ω, u ≠ 0 → ∀ γ : C, γ ≠ 0 → ∀ M : ℕ,
    w.σ u/u = w.c γ * (weightAt w m (t.A c)^1 / weightAt w m (t.A c)^M) → M = 1
  log : ∀ n : Fin l, ¬ ∃ f : Ω, (q:Ω)*w.σ f-f = delta w c m t + n.val

theorem kCompare (w : World C Ω E) (cop : Nat.Coprime q l)
    (c : I) (m : ℕ) (h : Site w t c m) (i j M : ℕ) (hj : 1 ≤ j) (u v : Ω) (hu : u ≠ 0) :
    let a := weightAt w m (t.A c)
    let δ := (Polynomial.X * (red C (t.A c)).derivative).eval₂ w.c (w.x^m) / a
    (q:Ω)^i * a * u = ((q:Ω)^j*a)^M * w.σ u →
    (M = 1 → ((q:Ω)^(j-1)*a)*v + (q:Ω)^(j-1)*a*
      (δ + ((j-1:ℕ):Ω) * (q:Ω)⁻¹ * (Nat.choose q 2:Ω)) = (q:Ω)^j*a*w.σ v) → False := by
  intro a δ U V
  have ha : a ≠ 0 := h.nz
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
  have hm1 : M = 1 := h.sep u hu γ hg M eq
  specialize V hm1
  let z : ZMod l := ((j-1 : ℕ) : ZMod l) * (q:ZMod l)⁻¹ * (Nat.choose q 2:ZMod l)
  have hz : (z.val : Ω) = ((j-1:ℕ):Ω) * (q:Ω)⁻¹ * (Nat.choose q 2:Ω) := by
    let φ := ZMod.castHom (dvd_refl l) Ω
    rw [← map_natCast φ,ZMod.natCast_zmod_val]
    simp only [z,map_mul,map_natCast,map_inv₀]
  apply h.log ⟨z.val,z.val_lt⟩
  refine ⟨v,?_⟩
  change (q:Ω) * w.σ v - v = δ + (z.val : Ω)
  rw [hz,sub_eq_iff_eq_add]
  apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero (j-1) qo) ha)
  conv at V => rhs; rw [show (q:Ω)^j = (q:Ω)^(j-1) * q by rw [← pow_succ,Nat.sub_add_cancel hj]]
  rw [mul_add,add_comm]
  exact (by ring : (q:Ω)^(j-1)*a*(q*w.σ v) = (q:Ω)^(j-1)*q*a*w.σ v).trans V.symm

variable (w : World C Ω E) (c : I) (m : ℕ)
variable [Infinite Ω]
theorem impossible (h : Site w t c m) (cop : Nat.Coprime q l)
    {A B : ℕ → ℕ → Ω} (s : Shape w c m t A B)
    {n : ℕ} (hn : 1 ≤ n) (P : Fin (n+1) → Polynomial Ω) (M : ℕ)
    (mon : (P (Fin.last n)).Monic) (deg : (P (Fin.last n)).natDegree = M)
    (eq : ∀ y, ∑ i, (P i).eval (linearized l A B (n+1) y i) =
      (A n n)^M * ∑ i, ((P i).map w.σ.toRingHom).eval (y i))
    (nz : ∃ i, (P i).coeff 1 ≠ 0) : False := by
  let u (i : Fin (n+1)) := (P i).coeff 1
  obtain ⟨i,hi,e⟩ := largest A (fun i k lt => (s.tri i k lt).1) u nz
  have H := linearTerms A B P w.σ _ eq
  let k : Fin (n+1) := ⟨n-1,by omega⟩
  apply II190.kCompare w cop c m h i n M hn (u i) (u k) hi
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

variable [IsAlgClosed Ω]
theorem diagonal (h : Site w t c m) (cop : Nat.Coprime q l)
    {A B : ℕ → ℕ → Ω} (s : Shape w c m t A B) (j : ℕ) :
    KDense (fun x : Fin (j+1) → Ω => chain l A B (j+1) (w.σ ∘ x)) := by
  have ha (n : ℕ) : A n n ≠ 0 := by
    rw [s.diag]
    refine mul_ne_zero (pow_ne_zero _ ?_) h.nz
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
    obtain ⟨R,M,_,_,mon,deg,_,eq,lin⟩ :=
      minimum l (Fin.last n) (nilpotents F) pr ⟨P,nz,van⟩ w.σ (linearized l A B (n+1))
        (poly A B) (stable F) (A n n) (ha n) (lastAxis A B n s.tri (s.rest n hn))
    exact II190.impossible w c m h cop s hn R M mon deg eq lin
omit [Infinite Ω] in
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

open II151
variable {K L : Type} [Field K] [NormedField L] [NormedAlgebra ℚ_[l] L]
    {j : K →+* L} {B : Type} [Fintype B] {J : ℕ}

theorem lemma310 (s : Columns l j G) (pos : ∀ i, 0 < s.len i)
    (e : B × Fin (J+1) ≃ Fin s.count) (rank : B → ℕ)
    (c : B → I) (m : B → ℕ) (site : ∀ b, Site w t (c b) (m b))
    (cop : Nat.Coprime q l) (A D : B → ℕ → ℕ → Ω)
    (sh : ∀ b, Shape w (c b) (m b) t (A b) (D b))
    (F : (Fin s.count → Ω) →+ (Fin s.count → Ω))
    (diag : ∀ b x, (∀ a, rank a < rank b → ∀ i, x (a,i) = 0) →
      ∀ i, F (x ∘ e.symm) (e (b,i)) =
        tower l w.σ (A b) (D b) (J+1) (fun k => x (b,k)) i)
    (U : (Fin s.dim → Ω) → Fin s.dim → Ω)
    (zero : U 0 = 0) (add : ∀ x y, U (plus s x y) = plus s (U x) (U y))
    (p : (Fin s.dim → Ω) → Fin s.count → Ω)
    (proj : ∀ x i, p x i = (vec s x i).coeff 0)
    (comm : ∀ x, p (U x) = F (p x))
    (r : Fin s.dim → ℕ) (cut : ℕ)
    (levels : ∀ i, r i < cut ↔ (s.index i).2.val = 0)
    (dep : ∀ i (x y : Fin s.dim → Ω), x i = y i → (∀ j, r j < r i → x j = y j) → U x i = U y i)
    (sur : ∀ i x, Function.Surjective (fun a => U (Function.update x i a) i)) :
    II150.dense {x | ∃ n : ℕ, 0 < n ∧ U^[n] x = 0} := by
  have lift (x y) (h : F y = p x) : ∃ z, p z = y ∧ U z = x := by
    let at0 (i : Fin s.count) := s.index.symm ⟨i,⟨0,pos i⟩⟩
    have read (z i) : p z i = z (at0 i) := by simp [proj,vec,pos i,at0]
    let a (i : Fin s.dim) := y (s.index i).1
    have init : p a = y := by funext i; rw [read]; simp [a,at0]
    have eq : p (U a) = p x := by rw [comm,init,h]
    have ok (i) (hi : r i < cut) : U a i = x i := by
      have E : at0 (s.index i).1 = i := by
        apply s.index.injective
        unfold at0
        rw [Equiv.apply_symm_apply]
        exact Sigma.ext rfl (heq_of_eq (Fin.ext ((levels i).mp hi).symm))
      have H := congrFun eq (s.index i).1
      rwa [read,read,E] at H
    obtain ⟨z,hz,out⟩ := II164.triangular r U dep sur a x cut ok
    refine ⟨z,?_,out⟩
    rw [← init]
    funext i
    rw [read,read]
    exact hz _ ((levels _).mpr (by unfold at0; rw [Equiv.apply_symm_apply]))
  have den : KDense F := by
    apply reindex e F
    let G' : (B × Fin (J+1) → Ω) →+ (B × Fin (J+1) → Ω) :=
      AddMonoidHom.mk' (fun x => F (x ∘ e.symm) ∘ e) (by
        intro x y
        rw [show (x+y) ∘ e.symm = x ∘ e.symm + y ∘ e.symm from rfl,map_add]
        rfl)
    apply blocks G' (fun b => tower l w.σ (A b) (D b) (J+1)) rank diag
    · intro b
      apply ontoChain w.σ (A b) (D b) J _ (sh b).tri
      intro i
      rw [(sh b).diag]
      refine mul_ne_zero (pow_ne_zero _ ?_) (site b).nz
      rw [Ne,CharP.cast_eq_zero_iff Ω l]
      exact hp.out.coprime_iff_not_dvd.mp cop.symm
    · exact fun b => II190.diagonal w (c b) (m b) (site b) cop (sh b) J
  refine II164.layers s pos _ ⟨1,by decide,zero⟩ ?_ ?_
  · rintro x ⟨a,ha,hx⟩ y ⟨b,hb,hy⟩
    have H (n : ℕ) : U^[n] (plus s x y) = plus s (U^[n] x) (U^[n] y) := by
      induction n with
      | zero => rfl
      | succ n ih => simp only [Function.iterate_succ_apply',ih,add]
    refine ⟨a+b,by omega,?_⟩
    rw [H,Function.iterate_add_apply U a b y,hy,Function.iterate_fixed zero,
      add_comm a b,Function.iterate_add_apply U b a x,hx,Function.iterate_fixed zero,
      II162.plus_zero]
  · intro P van
    apply den P
    rintro y ⟨n,hn,hy⟩
    have p0 : p 0 = 0 := by
      funext i
      simp [proj,vec]
    obtain ⟨z,hz,h⟩ := II164.liftKernel U F p p0 lift n y hy
    have E := van z ⟨n,hn,h⟩
    rwa [show (fun i => (vec s z i).coeff 0) = p z from (funext (proj z)).symm,hz] at E
end II190
