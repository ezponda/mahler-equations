import Lattices.Cut
namespace Cert
open ArticleI

def lookup (b : List Atom) (i : ℕ) : Name :=
  match b[i]? with
  | none => zero
  | some u => atom u

lemma polynomial_code (P : Polynomial K) :
    ∃ b, ∀ i, Rep (lookup b i) (embed (P.coeff i)) := by
  choose r h using fun i => atoms (P.coeff i)
  refine ⟨List.ofFn (fun j : Fin (P.natDegree+1) => r j.val),fun i => ?_⟩
  rw [lookup,List.getElem?_ofFn]
  by_cases lt : i < P.natDegree + 1
  · rw [dif_pos lt]; exact h i
  · rw [dif_neg lt,Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),map_zero]
    exact zero_ok

abbrev RHS := List Atom × List Atom × Atom
def rhs (R : RHS) : ℕ → ℕ → Name
| 0, _ => zero
| t+1, j => mul (atom R.2.2)
    (add (lookup R.1 j) (mul (const (rat (-1))) (total (fun i =>
       mul (lookup R.2.1 (i+1)) (rhs R t (j-(i+1)))) j)))

lemma negative : Rep (const (rat (-1))) (-1) := by simpa using literal (rat (-1))

lemma rhs_code {f : Series} (h : AllowedRHS f) :
    ∃ R : RHS, ∀ t j, j < t → Rep (rhs R t j) (component f j) := by
  obtain ⟨_,N,D,⟨nz,eq⟩,_⟩ := h
  obtain ⟨b,hb⟩ := polynomial_code N
  obtain ⟨d,hd⟩ := polynomial_code D
  obtain ⟨u,hu⟩ := atoms (D.eval 0)⁻¹
  let R : RHS := (b,d,u)
  refine ⟨R,?_⟩
  intro t
  induction t with
  | zero => intro j h; omega
  | succ t ih =>
    intro j lt
    let s (i : ℕ) := embed (D.coeff (i+1)) * component f (j-(i+1))
    have q : component f j = embed ((D.eval 0)⁻¹) *
        (embed (N.coeff j) + -1 * ∑ i ∈ Finset.range j, s i) := by
      have e := congrArg (PowerSeries.coeff j) eq
      rw [PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun a b => PowerSeries.coeff a (D : Series) * PowerSeries.coeff b f),
        Finset.sum_range_succ'] at e
      simp only [Polynomial.coeff_coe,Polynomial.coeff_zero_eq_eval_zero,Nat.sub_zero] at e
      have m := congrArg embed e
      simp only [map_add,map_sum,map_mul] at m
      unfold s component
      rw [← m,map_inv₀]
      apply mul_left_cancel₀ ((_root_.map_ne_zero embed).mpr nz)
      rw [mul_inv_cancel_left₀ ((_root_.map_ne_zero embed).mpr nz)]
      ring
    rw [q,rhs]
    apply hu.mul_ok
    apply (hb j).add_ok
    apply negative.mul_ok
    apply total_ok
    intro i hi
    exact (hd _).mul_ok (ih _ (by omega))

def finiteSum {w : ℕ} (a : Fin w → Name) :=
  total (fun i => if h : i < w then a ⟨i,h⟩ else zero) w
lemma finite_ok {w : ℕ} {a : Fin w → Name} {x : Fin w → ℂ}
    (h : ∀ i, Rep (a i) (x i)) : Rep (finiteSum a) (∑ i, x i) := by
  let g := fun i => if p : i < w then x ⟨i,p⟩ else 0
  have e : ∑ i, x i = ∑ i ∈ Finset.range w, g i := by
    rw [← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun i _ => by simp [g]
  rw [e]
  apply total_ok
  intro i hi
  simp only [g,dif_pos hi]
  exact h _

abbrev Legs := Σ w : ℕ, Fin w → ℕ × Atom
abbrev Equation := ℕ × Atom × RHS × Legs
def leg (j : ℕ) (u : ℕ × Atom) (b : ℕ → Name) : Name :=
  mul (atom u.2) (if u.1 ∣ j then b (j / u.1) else zero)
def solve (e : Equation) : ℕ → ℕ → Name
| 0, _ => zero
| t+1, j =>
   if j = 0 then zero else
   let i := e.1*j
   let a := e.2.2.2
   mul (atom e.2.1) (add (rhs e.2.2.1 (i+1) i)
     (mul (const (rat (-1))) (finiteSum (fun l => leg i (a.2 l) (solve e t)))))

lemma solve_code {S : Alphabet} {f : Series} (h : SolutionOn S f) :
    ∃ e : Equation, ∀ t j, j < t → Rep (solve e t j) (component f j) := by
  obtain ⟨hs,h0,P,hp,hr⟩ := h
  obtain ⟨a,ha,hm,hl,eq⟩ := atMinimum hs hp
  obtain ⟨r,rh⟩ := rhs_code hr
  let m := index S a
  let T := P.support.erase a
  let w := Fintype.card T
  let g : Fin w ≃ T := (Fintype.equivFin T).symm
  obtain ⟨u,hu⟩ := atoms (P.coeff a)⁻¹
  choose b hb using fun l => atoms (P.coeff (g l).val)
  let arms : Legs := ⟨w,fun l => (index S (g l).val,b l)⟩
  let e : Equation := (m,u,r,arms)
  refine ⟨e,?_⟩
  intro t
  induction t with
  | zero => intro j lt; omega
  | succ t ih =>
    intro j lt
    rw [solve]
    by_cases hj : j = 0
    · rw [if_pos hj,hj,component,PowerSeries.coeff_zero_eq_constantCoeff_apply,h0,map_zero]
      exact zero_ok
    rw [if_neg hj]
    let W := fun v => embed (P.coeff v) * component (V (index S v) f) (m*j)
    have sm : ∑ l, W (g l).val = ∑ v ∈ T, W v :=
      (g.sum_comp (fun i => W i.val)).trans (Finset.sum_coe_sort T W)
    have q : component f j = embed ((P.coeff a)⁻¹) *
        (component (applyOp S P f) (m*j) + -1 * ∑ l, W (g l).val) := by
      have ne := (_root_.map_ne_zero embed).mpr (MvPolynomial.mem_support_iff.mp ha)
      rw [sm,map_inv₀]
      apply mul_left_cancel₀ ne
      rw [mul_inv_cancel_left₀ ne,eq]
      simp only [W,T,m,neg_one_mul,sub_eq_add_neg]
    rw [q]
    apply hu.mul_ok
    apply (rh _ _ (Nat.lt_succ_self _)).add_ok
    apply negative.mul_ok
    apply finite_ok
    intro l
    let v := index S (g l).val
    have mv : m < v := hl _ (g l).property
    have ltj : m*j/v < j := (Nat.div_lt_iff_lt_mul (lt_trans hm mv)).mpr
      (by rw [Nat.mul_comm j]; exact Nat.mul_lt_mul_of_pos_right mv (Nat.pos_of_ne_zero hj))
    apply (hb l).mul_ok
    change Rep (if v ∣ m*j then solve e t (m*j/v) else zero)
      (component (V v f) (m*j))
    rw [component,V,PowerSeries.coeff_mk]
    split
    · exact ih _ (by omega)
    · rw [map_zero]; exact zero_ok

abbrev FinVal := Equation × Atom × ℕ
def finite (b : FinVal) : Name :=
  cut b.2.2 (fun i => mul (solve b.1 (i+1) i) (power (atom b.2.1) i))

theorem all_finite {α : K} (ha : InDisc α) (f : Lattice.FiniteSolutions) :
    ∃ b, Rep (finite b) (Lattice.evaluation α f) := by
  obtain ⟨S,h⟩ := f.property
  obtain ⟨e,he⟩ := solve_code h
  obtain ⟨u,hu⟩ := atoms α
  obtain ⟨D,hd⟩ := solution_cut α ha f
  exact ⟨(e,u,D),cut_ok (fun i => (he _ i (Nat.lt_succ_self i)).mul_ok
    (hu.power_ok i)) hd⟩
end Cert
