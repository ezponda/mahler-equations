import RaySplit

/-! Reconstruction at a single radius. Labels are functions on the slot type,
including the unique function on no slots. No divisibility witness is counted. -/
noncomputable section
namespace ArticleI.Grid
open Finset MvPolynomial
open scoped Classical
variable {S T U B H : Type} [Fintype S] [Fintype T] [Fintype U] [Fintype B] [Fintype H]

theorem contract (l : S → B → ℂ) (v : H → S → B → ℂ) (f : H → ℂ) :
    (∑ b : S → B, (∏ i, l i (b i)) * ∑ h, f h * ∏ i, v h i (b i)) =
      ∑ h, f h * ∏ i, ∑ b, l i b * v h i b := by
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro h _
  rw [Fintype.prod_sum,mul_sum]
  apply sum_congr rfl
  intro b _
  rw [prod_mul_distrib,mul_left_comm]

theorem erase (l : S → B → ℂ) (v : H → S → B → ℂ) (f : H → ℂ)
    (input : H → S → ℕ) (output : S → ℕ)
    (top : ∀ h, ∑ i, input h i ≤ ∑ i, output i)
    (drop : ∀ h i, (∑ b, l i b * v h i b) ≠ 0 → output i ≤ input h i)
    (strict : ∀ h, ∃ i, (∑ b, l i b * v h i b) ≠ 0 → output i < input h i) :
    (∑ b : S → B, (∏ i, l i (b i)) * ∑ h, f h * ∏ i, v h i (b i)) = 0 := by
  rw [contract]
  apply sum_eq_zero
  intro h _
  apply mul_eq_zero_of_right
  by_contra nz
  obtain ⟨i,hi⟩ := strict h
  exact topConductor (input h) output (fun j => j = i)
    (fun j => ∑ b, l j b * v h j b) (top h)
    (fun j hj => ⟨drop h j hj,fun e => by subst j; exact hi hj⟩) nz i rfl

theorem cost (l : S → B → ℂ) (M : ℝ) (bound : ∀ i, ∑ b, ‖l i b‖ ≤ M) :
    ∑ b : S → B, ‖∏ i, l i (b i)‖ ≤ M ^ Fintype.card S := by
  simp_rw [norm_prod]
  rw [← Fintype.prod_sum (fun i b => ‖l i b‖)]
  simpa using prod_le_prod₀ (s:=univ) (f:=fun i => ∑ b, ‖l i b‖) (g:=fun _ => M)
    (fun _ _ => by positivity) (fun i _ => bound i)

variable {J : Type} {g : J → Series} {z : J → ℂ} {P : MvPolynomial J ℚ} {k w : ℕ}

def raise (a : Sample g z P k w) (hw : 1 ≤ (w:ℝ)) {e : ℕ} (he : k ≤ e) :
    Sample g z P e w where
  x := a.x
  W := a.W
  A := a.A
  le := a.le
  cap := a.cap.trans (Nat.pow_le_pow_right (by exact_mod_cast hw) he)
  integral := a.integral
  left := a.left
  right := a.right
  growth i := (a.growth i).trans (mul_le_mul (pow_le_pow_right₀ hw he)
    (pow_le_pow_right₀ (by simp) he) (by positivity) (by positivity))
  up := a.up.trans (pow_le_pow_right₀ hw he)

def undo (a : Sample g z P k w) := (embed (a.W.coeff 0))⁻¹

theorem undo_le (a : Sample g z P k w) (nz : a.W.coeff 0 ≠ 0) : ‖undo a‖ ≤ 1 := by
  obtain ⟨d,hd⟩ := a.integral 0
  have dn : d ≠ 0 := by intro e; apply nz; simp [hd,e]
  rw [undo,hd,map_intCast,norm_inv,Complex.norm_intCast]
  exact inv_le_one_of_one_le₀ (by exact_mod_cast Int.one_le_abs dn)

theorem undo_mul (a : Sample g z P k w) (nz : a.W.coeff 0 ≠ 0) :
    undo a * a.value = aeval z a.A := by
  have hn : embed (a.W.coeff 0) ≠ 0 := (map_ne_zero_iff embed embed.injective).mpr nz
  rw [undo,Sample.value,inv_mul_cancel_left₀ hn]

/-- A local multiplier is a polynomial times a periodic factor. If the
requested conductor cannot descend to f/p, the projection annihilates
all polynomial moments through the order cap on each reduced fibre.
Taking p = 1 also handles unshifted tests. -/
def ResidueTest (l v : B → ℂ) (f out : ℕ) (p : ℕ) :=
  ∃ (b : ℕ) (c : ℤ) (u : B → ℤ) (ψ : ℤ → ℂ) (P : Polynomial ℂ)
    (D : ℕ) (V : Type) (_ : Fintype V) (proj : B → V),
    p ∣ f ∧ p ∣ b ∧ P.natDegree ≤ D ∧
    (∀ x y, x ≡ y [ZMOD (f:ℤ)] → ψ x = ψ y) ∧
    (∀ i j, proj i = proj j → u i ≡ u j [ZMOD (↑(f/p) : ℤ)]) ∧
    (∀ i, v i = P.eval (u i : ℂ) * ψ ((b:ℤ)*u i-c)) ∧
    (¬ out ∣ f/p → ∀ a, ∀ e ≤ D, ∑ i with proj i = a, l i * (u i : ℂ)^e = 0)

theorem conductor {l v : B → ℂ} {f out p : ℕ} (h : ResidueTest l v f out p)
    (nz : (∑ i, l i * v i) ≠ 0) : out ∣ f/p := by
  obtain ⟨b,c,u,ψ,P,D,V,fv,proj,pf,pb,deg,period,same,read,zero⟩ := h
  by_contra bad
  apply nz
  simp_rw [read,← mul_assoc]
  apply killFibres proj
  · intro a
    have ev (i : B) : P.eval (u i : ℂ) =
        ∑ e ∈ P.support, P.coeff e * (u i : ℂ)^e := by
      rw [Polynomial.eval_eq_sum]; rfl
    simp_rw [ev,mul_sum]
    rw [sum_comm]
    apply sum_eq_zero
    intro e he
    simp_rw [mul_left_comm (l _) (P.coeff e)]
    rw [← mul_sum,zero bad a e ((Polynomial.le_natDegree_of_ne_zero
      (Polynomial.mem_support_iff.mp he)).trans deg),mul_zero]
  · intro i j eq
    exact period _ _ (reducedResidue pf pb (same i j eq) c)

/-- Slots that cannot survive may also vanish by type orthogonality.
The first alternative covers slots without a regular conductor. -/
def Local (l v : B → ℂ) (f out : ℕ) (active : Prop) :=
  (out ≤ f ∧ ¬active) ∨ (∑ i, l i * v i) = 0 ∨
    (0 < f ∧ ∃ p, (active → 1 < p) ∧ ResidueTest l v f out p)

theorem localBound {l v : B → ℂ} {f out : ℕ} {active : Prop}
    (h : Local l v f out active) (nz : (∑ i, l i * v i) ≠ 0) :
    out ≤ f ∧ (active → out < f) := by
  rcases h with h | h | ⟨hf,p,act,test⟩
  · exact ⟨h.1,fun a => (h.2 a).elim⟩
  · exact (nz h).elim
  have dv := conductor test nz
  obtain ⟨b,c,u,ψ,P,D,V,fv,proj,pf,_⟩ := test
  have le := Nat.le_of_dvd (Nat.div_pos (Nat.le_of_dvd hf pf) (Nat.pos_of_dvd_of_pos pf hf)) dv
  exact ⟨le.trans (Nat.div_le_self _ _),fun a => le.trans_lt (Nat.div_lt_self hf (act a))⟩

/-- At fixed rows the multiplier labels form a Cartesian product. The output
of projection on an unshifted factor is a row entry. Every other term
has a slot with strict conductor loss or zero projection. -/
structure Data (S T U B H : Type) [Fintype S] [Fintype T] [Fintype U] [Fintype B] [Fintype H]
    (g : J → Series) (z : J → ℂ) (P : MvPolynomial J ℚ) (k w : ℕ)
    (F : (S → U) → (J → ℂ) → ℂ) (key : S → U) where
  a : (S → T) → (S → B) → Sample g z P k w
  nz : ∀ t b, (a t b).W.coeff 0 ≠ 0
  row : S → T → U → ℂ
  invRow : S → T → ℂ
  dual : ∀ i j, ∑ t, invRow i t * row i t j = if j = key i then 1 else 0
  rows : ∀ i, ∑ t, ‖invRow i t‖ ≤ (w:ℝ)^k
  l : (S → T) → S → B → ℂ
  localCost : ∀ t i, ∑ b, ‖l t i b‖ ≤ (w:ℝ)^k
  v : (S → T) → (S → U) → S → B → ℂ
  good : ∀ t j i, ∑ b, l t i b * v t j i b = row i (t i) (j i)
  bad : (S → T) → H → S → B → ℂ
  coeff : (S → T) → H → (J → ℂ) → ℂ
  input : H → S → ℕ
  output : S → ℕ
  top : ∀ h, ∑ i, input h i ≤ ∑ i, output i
  active : H → S → Prop
  hit : ∀ h, ∃ i, active h i
  checkSlot : ∀ t h i, Local (l t i) (bad t h i) (input h i) (output i) (active h i)
  expansion : ∀ t b (u : J → ℂ), aeval u (a t b).A =
    (∑ j, F j u * ∏ i, v t j i (b i)) + ∑ h, coeff t h u * ∏ i, bad t h i (b i)

variable {F : (S → U) → (J → ℂ) → ℂ} {key : S → U}
variable (d : Data S T U B H g z P k w F key)

def weights (p : (S → T) × (S → B)) :=
  (∏ i, d.invRow i (p.1 i)) * ((∏ i, d.l p.1 i (p.2 i)) * undo (d.a p.1 p.2))

theorem recover :
    ∑ p, weights d p * (d.a p.1 p.2).value = F key z := by
  rw [Fintype.sum_prod_type,← tensorEntry d.invRow d.row (fun j => F j z) key d.dual]
  apply sum_congr rfl
  intro t _
  simp only [weights,mul_assoc,undo_mul _ (d.nz _ _),d.expansion,mul_add,sum_add_distrib,
    ← mul_sum]
  rw [erase (d.l t) (d.bad t) (fun h => d.coeff t h z) d.input d.output d.top
    (fun h i nz => (localBound (d.checkSlot t h i) nz).1)
    (fun h => (d.hit h).imp fun i hi nz => (localBound (d.checkSlot t h i) nz).2 hi),
    contract,mul_zero,add_zero]
  simp_rw [d.good]

theorem totalCost :
    ∑ p, ‖weights d p‖ ≤ (w:ℝ)^(k*Fintype.card S+k*Fintype.card S) := by
  rw [Fintype.sum_prod_type,pow_add,pow_mul]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (cost d.invRow _ d.rows) (by positivity))
  rw [sum_mul]
  apply sum_le_sum
  intro t _
  simp only [weights,norm_mul,← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  refine le_trans (sum_le_sum ?_) (cost (d.l t) _ (d.localCost t))
  intro b _
  exact mul_le_of_le_one_right (norm_nonneg _) (undo_le _ (d.nz t b))

end ArticleI.Grid
