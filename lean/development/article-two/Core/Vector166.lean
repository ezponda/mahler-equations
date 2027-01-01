import Core.Diagonal166
import Core.Fiber164
noncomputable section
namespace II166
open II106 II150 MvPolynomial Finset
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

def vectorMap (l : ℕ) (σ : Ω ≃+* Ω) (A B : ℕ → ℕ → Ω)
    {v : ℕ} (U : Matrix (Fin v) (Fin v) Ω) (J : ℕ)
    (x : Fin v × Fin (J+1) → Ω) (z : Fin v × Fin (J+1)) :=
  ∑ k : Fin (J+1), (A z.2 k * σ (x (z.1,k)) +
    B z.2 k * ∑ b : Fin v, U z.1 b * (σ (x (b,k)))^l)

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
theorem vector (w : World C Ω E) (c : I) (m : ℕ) (h : Local21 t w)
    (cop : Nat.Coprime q l) (hm : valid l q m) {A B : ℕ → ℕ → Ω}
    (s : Shape w c m t A B) (J : ℕ) {v : ℕ} (M U : Matrix (Fin v) (Fin v) Ω)
    (inv : IsUnit M) (tw : ∀ i j, (∑ k, M i k*U k j)=(M i j)^l)
    (fix : ∀ i j, w.σ (M i j)=M i j) :
    KDense (vectorMap l w.σ A B U J) ∧ Function.Surjective (vectorMap l w.σ A B U J) := by
  let f (y : Fin (J+1) → Ω) := chain l A B (J+1) (w.σ ∘ y)
  let F := vectorMap l w.σ A B U J
  have ha (n : ℕ) : A n n ≠ 0 := by
    rw [s.diag]
    refine mul_ne_zero (pow_ne_zero _ ?_) (h.2.1 c m hm).1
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
end II166
