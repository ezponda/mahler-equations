import ArticleOne.I4ContactoAssembly
open ArticleI Finset Real
open scoped Classical
namespace I4Contacto
noncomputable section
variable {S : Alphabet}
def layer (S : Alphabet) (r C : ℝ) (n : ℕ) (b : Expn S) :=
  ⌊n*r+C-log (index S b)⌋₊+1

lemma layerBox (hs : PrimeSet S) (x : S) (u : Expn S) (r A C : ℝ)
    (pr : 0 < r) (pa : 0 ≤ A) (pc : 0 ≤ C) :
    ∃ M : ℕ, ∀ n b, Located hs x u r A C n b → ∀ j,
      |(u x:ℝ)*b j - (u j:ℝ)*n| ≤ M * (layer S r C n b:ℝ) := by
  obtain ⟨H,_,h⟩ := finiteUpper (univ : Finset S) (fun j => (u j:ℝ)/r)
  refine ⟨⌈C+A+H⌉₊,?_⟩
  intro n b loc j
  let l := layer S r C n b
  have one : (1:ℝ) ≤ l := by exact_mod_cast (show 1 ≤ l by unfold l layer; omega)
  have low : (b x:ℝ) ≤ n := by exact_mod_cast loc.low.le
  have hi : n*r+C-log (index S b) < (l:ℝ) := by
    unfold l layer
    rw [Nat.cast_add,Nat.cast_one]
    exact Nat.lt_floor_add_one _
  have top := loc.top
  change log (index S b)-b x*r ≤ C at top
  have t := loc.near j
  change |(u x:ℝ)*b j - (u j:ℝ)*b x| ≤ C - A*(log (index S b)-b x*r) at t
  have e : -(log (index S b)-b x*r) ≤ (l:ℝ) := by nlinarith
  have d : (u j:ℝ)*(n-b x:ℝ) ≤ H*l := by
    have a := (div_le_iff₀ pr).mp (h j (mem_univ j))
    have z : 0 ≤ H := (by positivity : 0 ≤ (u j:ℝ)/r).trans (h j (mem_univ j))
    calc
      _ ≤ H*r*(n-b x:ℝ) := mul_le_mul_of_nonneg_right a (by linarith)
      _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (by nlinarith) z
  apply le_trans _ (mul_le_mul_of_nonneg_right (Nat.le_ceil (C+A+H)) (Nat.cast_nonneg l))
  have g : (0:ℝ) ≤ (u j:ℝ)*(n-b x:ℝ) := by exact mul_nonneg (by positivity) (by linarith)
  rw [abs_le] at t ⊢
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left e pa,mul_le_mul_of_nonneg_left one pc]

lemma layerCount (x : S) (u : Expn S) (px : 0 < u x) (n M l : ℕ) (pl : 0 < l)
    (s : Finset (Expn S))
    (box : ∀ b ∈ s, ∀ j, |(u x:ℝ)*b j - (u j:ℝ)*n| ≤ M * (l:ℝ)) :
    s.card ≤ ((2*M+1)*l)^Fintype.card S := by
  let d := (2*M+1)*l
  have pd : 0 < d := by unfold d; positivity
  let f := fun (b : Expn S) (j : S) => (⟨b j % d,Nat.mod_lt _ pd⟩ : Fin d)
  suffices s.card ≤ (univ : Finset (S → Fin d)).card by simpa [Fintype.card_fun,d] using this
  apply card_le_card_of_injOn f (fun _ _ => mem_univ _)
  intro b hb c hc eq
  ext j
  have h : b j % d = c j % d := congrArg Fin.val (congrFun eq j)
  have a := abs_le.mp (box b hb j)
  have e := abs_le.mp (box c hc j)
  have step (i k : ℕ) (lt : i < k) (md : i % d = k % d) : i+d ≤ k := by
    have := Nat.mod_add_div i d
    have := Nat.mod_add_div k d
    have le : i/d < k/d := by
      by_contra! no
      have := Nat.mul_le_mul_left d no
      omega
    have := Nat.mul_le_mul_left d le
    rw [Nat.mul_succ] at this
    omega
  have gap (i k : ℕ) (t : i+d ≤ k) : (u x:ℝ)*i + 2*M*(l:ℝ) < (u x:ℝ)*k := by
    have g := Nat.mul_le_mul_left (u x) t
    rw [Nat.mul_add] at g
    have m := Nat.le_mul_of_pos_left d px
    have dl : 2*M*l < d := by unfold d; rw [Nat.add_mul,one_mul]; omega
    exact_mod_cast (show u x*i+2*M*l < u x*k by omega)
  rcases lt_trichotomy (b j) (c j) with lt|eq'|gt
  · linarith [gap _ _ (step _ _ lt h)]
  · exact eq'
  · linarith [gap _ _ (step _ _ gt h.symm)]
