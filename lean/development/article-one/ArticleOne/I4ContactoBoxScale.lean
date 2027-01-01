import ArticleOne.I4ContactoBoxes
open ArticleI Finset
open scoped Classical
namespace I4Contacto.Effective
noncomputable section
variable {ι : Type} [Fintype ι] {D : ι → ℕ} {d J H M G : ℕ}

def limits (D : ι → ℕ) (d J H : ℕ) (i : ι) := d*(J*H)/D i

lemma inBox {A : Set ℕ} (p : ∀ i, 0 < D i)
    (div : ∀ n ∈ A, n ≤ J*H ∧ ∃ i, D i ∣ n) {t : ℕ} (h : t ∈ sumsAtMost A d) :
    (t:ℤ) ∈ small D (limits D d J H) := by
  have rep : ∃ v : ι → ℕ, (∀ i, v i*D i ≤ d*(J*H)) ∧ ∑ i, v i*D i = t := by
    induction d generalizing t with
    | zero =>
      have e : t = 0 := h
      exact ⟨0,by simp,by simp [e]⟩
    | succ d ih =>
      rcases h with ht|⟨a,ha,b,hb,rfl⟩
      · obtain ⟨v,hv,e⟩ := ih ht
        exact ⟨v,fun i => (hv i).trans (Nat.mul_le_mul_right _ (Nat.le_succ _)),e⟩
      obtain ⟨v,hv,e⟩ := ih ha
      obtain ⟨l,i,k,rfl⟩ := div b hb
      refine ⟨fun j => v j + if j=i then k else 0,?_,?_⟩
      · intro j
        rw [add_mul,Nat.succ_mul]
        apply Nat.add_le_add (hv j)
        split
        · subst j; rwa [mul_comm]
        simp
      simp only [add_mul,sum_add_distrib,ite_mul,zero_mul,sum_ite_eq',mem_univ,if_true,e,mul_comm k]
  obtain ⟨v,hv,e⟩ := rep
  apply boxMem.mpr
  refine ⟨fun i => v i,fun i => ⟨Int.natCast_nonneg _,by dsimp [limits]; exact_mod_cast (Nat.le_div_iff_mul_le (p i)).mpr (hv i)⟩,?_⟩
  dsimp [value]
  exact_mod_cast e

def NoShort (D N : ι → ℕ) (G : ℕ) :=
  ∀ v : ι → ℤ, (∀ i, |v i| ≤ 2*(N i:ℤ)) → |value D v| ≤ G → value D v = 0

theorem boxScale {I : Type} {S : Alphabet} {f : I → Series} {M₀ : ℕ}
    (hs : PrimeSet S) (sol : ∀ i, SolutionOn S (f i))
    (a : ∀ i, Data S (f i)) (hm : M₀ ≤ M) (pm : 0 < M) (gh : M^2 < H) (hi : H ≤ 4^M)
    (p : ∀ i, 0 < D i)
    (div : ∀ t, support a t → H ≤ t*M^(Fintype.card S+2) → t ≤ J*H → ∃ i, D i ∣ t)
    (gap : NoShort D (limits D d J H) (M^2)) :
    Available51 hs a d J M₀ (density (3^Fintype.card ι)) H := by
  let N := limits D d J H
  have incl (n) (hn : n ∈ multipleSet S H M J (support a)) : n ≤ J*H ∧ ∃ i, D i ∣ n := by
    obtain ⟨pn,l,t,_,s,b,dv⟩ := hn
    obtain ⟨i,u⟩ := div t s b ((Nat.le_of_dvd pn dv).trans l)
    exact ⟨l,i,u.trans dv⟩
  apply availableOfPacking hs sol a hm pm gh hi (small D N) (wide D N) _ (tripleCost D N)
  · exact fun _ hz _ ht _ hu => triple hz (inBox p incl ht) (inBox p incl hu)
  · intro z hz w hw l r
    obtain ⟨x,hx,rfl⟩ := boxMem.mp hz
    obtain ⟨y,hy,rfl⟩ := boxMem.mp hw
    have e : value D (fun i => x i-y i) = value D x-value D y := by
      simp only [value,sub_mul,sum_sub_distrib]
    apply sub_eq_zero.mp
    rw [← e]
    apply gap
    · intro i
      specialize hx i; specialize hy i
      simp only [Pi.zero_apply] at hx
      rw [abs_le]
      change _ ∧ _ ≤ 2*(N i:ℤ)
      exact ⟨by change -(2*(N i:ℤ)) ≤ _; omega,by omega⟩
    rw [e,abs_le]
    exact ⟨l,r⟩
  exact ⟨0,boxMem.mpr ⟨0,by simp,by simp [value]⟩⟩
