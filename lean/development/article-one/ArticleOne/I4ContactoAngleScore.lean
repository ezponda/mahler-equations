import ArticleOne.I4ContactoAngleKernel
import ArticleOne.I4ContactoAnglePhase
import ArticleOne.I4ContactoDense
open Real Finset
open scoped Classical
namespace I4Contacto.Angles

theorem nearAdd {θ e f : ℝ} {a b : ℕ} (u : near θ a e) (v : near θ b f) :
    near θ (a+b) (e+f) := by
  obtain ⟨k,h⟩ := u
  obtain ⟨l,g⟩ := v
  refine ⟨k+l,?_⟩
  push_cast
  rw [show (a+b:ℝ)*θ-((k:ℝ)+l)=(a*θ-k)+(b*θ-l) by ring]
  exact (abs_add_le ..).trans (add_le_add h g)

theorem sumExceptions {ι : Type} (θ : ι → ℝ) (A : Set ℕ) {δ : ℝ} (pd : 0 ≤ δ)
    (test : ∀ a ∈ A, ∃ E : Finset ι, E.card ≤ 1 ∧ ∀ i ∉ E, near (θ i) a δ)
    (d n : ℕ) (h : n ∈ sumsAtMost A d) :
    ∃ E : Finset ι, E.card ≤ d ∧ ∀ i ∉ E, near (θ i) n (d*δ) := by
  induction d generalizing n with
  | zero =>
    have e : n = 0 := h
    subst n
    exact ⟨∅,by simp,fun _ _ => ⟨0,by simp⟩⟩
  | succ d ih =>
    rcases h with hn|⟨a,ha,b,hb,rfl⟩
    · obtain ⟨E,z,e⟩ := ih _ hn
      refine ⟨E,by omega,fun i hi => ?_⟩
      obtain ⟨k,h⟩ := e i hi
      exact ⟨k,h.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ d) pd)⟩
    obtain ⟨E,l,e⟩ := ih _ ha
    obtain ⟨F,u,f⟩ := test b hb
    refine ⟨E ∪ F,(card_union_le _ _).trans (by omega),fun i hi => ?_⟩
    have r := nearAdd (e i (fun z => hi (mem_union_left _ z)))
      (f i (fun z => hi (mem_union_right _ z)))
    simpa [Nat.cast_succ,add_mul] using r

lemma scoreDrift {ι : Type} [Fintype ι] (sgn : ι → ℤ → ℤ)
    (unit : ∀ i x, |sgn i x| ≤ 1) {x y : ℤ} (E : Finset ι)
    (ok : ∀ i ∉ E, sgn i x = sgn i y) :
    |(∑ i, sgn i x) - ∑ i, sgn i y| ≤ 2*E.card := by
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have h (i : ι) : |sgn i x-sgn i y| ≤ (if i ∈ E then 2 else 0 : ℤ) := by
    split
    · exact (abs_sub _ _).trans (by linarith [unit i x,unit i y])
    simp [ok i (by assumption)]
  exact (sum_le_sum fun i _ => h i).trans (by simp [mul_comm])

theorem scoreSeparation {ι : Type} [Fintype ι] (θ : ι → ℝ) (sgn : ι → ℤ → ℤ)
    (unit : ∀ i x, |sgn i x| ≤ 1) {A : Set ℕ} {δ : ℝ} (pd : 0 ≤ δ) {d G : ℕ}
    (test : ∀ a ∈ A, ∃ E : Finset ι, E.card ≤ 1 ∧ ∀ i ∉ E, near (θ i) a δ)
    (C : List ℤ) (z : ℤ)
    (margin : ∀ j ∈ C, ∀ h : ℤ, |h| ≤ G → ∀ i n, near (θ i) n (d*δ) →
      sgn i (j+h+n) = sgn i (j+h))
    (top : ∀ j ∈ C, z+2*d ≤ ∑ i, sgn i j)
    (quiet : ∀ j ∈ C, ∀ h : ℤ, h ≠ 0 → |h| ≤ G → (∑ i, sgn i (j+h)) < z-2*d) :
    ∀ a ∈ shifted C A d, ∀ b ∈ shifted C A d, a < b → a+G < b := by
  rintro a ⟨j,hj,t,ht,rfl⟩ b ⟨k,hk,u,hu,rfl⟩ l
  obtain ⟨E,cE,hE⟩ := sumExceptions θ A pd test d t ht
  obtain ⟨F,cF,hF⟩ := sumExceptions θ A pd test d u hu
  let h : ℤ := (k:ℤ)+u-((j:ℤ)+t)
  by_contra! p
  have hp : 0 < h := by dsimp [h]; omega
  have hb : |h| ≤ (G:ℤ) := by rw [abs_of_pos hp]; dsimp [h]; omega
  have dE := abs_le.mp (scoreDrift sgn unit E
    (fun i hi => margin j hj h hb i t (hE i hi)))
  have dF := abs_le.mp (scoreDrift (x := (k:ℤ)+u) (y:=k) sgn unit F
    (fun i hi => by simpa using margin k hk 0 (by simp) i u (hF i hi)))
  have q := quiet j hj h hp.ne' hb
  have a : (j:ℤ)+h+t = (k:ℤ)+u := by dsimp [h]; ring
  rw [a] at dE
  have v := top k hk
  nlinarith only [dE.2,dF.1,q,v,show (E.card:ℤ) ≤ d by exact_mod_cast cE,
    show (F.card:ℤ) ≤ d by exact_mod_cast cF]
