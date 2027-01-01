import Lattices.Gauss
namespace Cert
open Filter Topology Polynomial ArticleI
abbrev Atom := G × G × List ℚ

def gp (x : G) : ℕ → G
| 0 => rat 1
| n+1 => times (gp x n) x
def gs (f : ℕ → G) : ℕ → G
| 0 => rat 0
| n+1 => plus (gs f n) (f n)
lemma gp_ok (x : G) (j : ℕ) : val (gp x j) = val x ^ j := by
  induction j with
  | zero => simp [gp]
  | succ j ih => rw [gp,mul_val,ih,pow_succ]
lemma gs_ok (f : ℕ → G) (j : ℕ) :
    val (gs f j) = ∑ i ∈ Finset.range j, val (f i) := by
  induction j with
  | zero => simp [gs]
  | succ j ih => rw [gs,add_val,ih,Finset.sum_range_succ]

def readPoly (L : List ℚ) (z : G) : G :=
  gs (fun j => times (rat (L[j]?.getD 0)) (gp z j)) L.length
noncomputable def poly (p : Polynomial ℚ) :=
  List.ofFn fun i : Fin (p.natDegree+1) => p.coeff i.val
lemma read_ok (p : Polynomial ℚ) (z : G) :
    val (readPoly (poly p) z) = eval (val z) (p.map (algebraMap ℚ ℂ)) := by
  rw [← eval₂_eq_eval_map,eval₂_eq_sum_range,readPoly,gs_ok]
  simp only [poly,List.length_ofFn]
  apply Finset.sum_congr rfl
  intro i hi
  have b : i < (List.ofFn fun i : Fin (p.natDegree+1) => p.coeff i.val).length := by
    simpa using Finset.mem_range.mp hi
  rw [mul_val,rat_val,gp_ok,List.getElem?_eq_getElem b]
  simp only [Option.getD_some,List.getElem_ofFn,eq_ratCast]

def step (a : Atom) (z : G) := plus z (times a.2.1 (readPoly a.2.2 z))
def atom (a : Atom) : Name := fun t => (step a)^[t] a.1

lemma perturb (x : ℂ) (hx : x ≠ 0) : ∃ c : G, ‖1 + val c * x‖ < 1/2 := by
  have p := norm_pos_iff.mpr hx
  obtain ⟨c,h⟩ := dense (-(x⁻¹)) (show (0:ℝ) < (1/2)/‖x‖ by positivity)
  refine ⟨c,?_⟩
  rw [lt_div_iff₀ p,← norm_mul,sub_neg_eq_add,add_mul,inv_mul_cancel₀ hx,add_comm] at h
  exact h

theorem atoms (x : K) : ∃ a : Atom, Rep (atom a) (embed x) := by
  let z := embed x
  have alg : IsAlgebraic ℚ z := mem_algebraicClosure_iff.mp x.property
  let P := minpoly ℚ z
  let Q := P.map (algebraMap ℚ ℂ)
  have sep : Q.Separable := (minpoly.irreducible alg.isIntegral).separable.map
  have rt : Q.IsRoot z := by
    change eval z (P.map (algebraMap ℚ ℂ)) = 0
    rw [← eval₂_eq_eval_map,← aeval_def]
    exact minpoly.aeval _ _
  obtain ⟨D,eq⟩ := dvd_iff_isRoot.mpr rt
  rw [eq] at sep
  have dn : eval z D ≠ 0 := by
    have nd := (sep.isCoprime.map (evalRingHom z)).ne_zero_or_ne_zero
    simpa using nd
  obtain ⟨c,hc⟩ := perturb _ dn
  have cont : Continuous (fun w : ℂ => ‖1 + val c * eval w D‖) :=
    (continuous_const.add (continuous_const.mul D.continuous)).norm
  obtain ⟨δ,hδ,ball⟩ := Metric.eventually_nhds_iff.mp
    (cont.continuousAt.eventually (gt_mem_nhds hc))
  obtain ⟨y,hy⟩ := dense z (lt_min hδ zero_lt_one)
  let a : Atom := (y,c,poly P)
  have good (t : ℕ) : ‖val (atom a t) - z‖ < δ ∧ ‖val (atom a t) - z‖ ≤ tol t := by
    induction t with
    | zero => exact ⟨(lt_min_iff.mp hy).1,by simpa [tol,atom,a] using (lt_min_iff.mp hy).2.le⟩
    | succ t ih =>
      let w := atom a t
      have small : ‖1 + val c * eval (val w) D‖ < 1/2 :=
        ball (y := val w) (by rw [dist_eq_norm]; exact ih.1)
      have e : val (atom a (t+1)) - z = (val w-z)*(1+val c*eval (val w) D) := by
        change val ((step a)^[t+1] a.1) - z = _
        rw [Function.iterate_succ_apply']
        change val (plus w (times c (readPoly (poly P) w))) - z = _
        rw [add_val,mul_val,read_ok]
        change val w + val c * eval (val w) Q - z = _
        rw [eq,eval_mul,eval_sub,eval_X,eval_C]
        ring
      rw [e,norm_mul,half]
      have h := mul_le_mul_of_nonneg_left small.le (norm_nonneg (val w-z))
      change ‖val w-z‖ < δ ∧ ‖val w-z‖ ≤ tol t at ih
      constructor <;> linarith
  exact ⟨a,fun t => (good t).2⟩
end Cert
