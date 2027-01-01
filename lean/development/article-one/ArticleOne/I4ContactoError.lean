import ArticleOne.I4ContactoRoom
open ArticleI Finset Real
open scoped Classical
namespace I4Contacto
noncomputable section
variable {S : Alphabet} {I : Type} {hs : PrimeSet S} {f : I → Series} {a : ∀ i, PrefixData S (f i)}

def lossPower (ctl : CutControl hs a) (d : ℕ) :=
  2+2*⌈(ctl.D:ℝ)*ctl.B⌉₊*(d*(ctl.k+1))

theorem errorRoom (ctl : CutControl hs a) (d : ℕ) {r ρ η e : ℝ} (pr : 0 < r)
    (pe : 0 ≤ e) (pn : 0 ≤ η) (gap : e*ρ < r/2) :
    ∃ M₀ : ℕ, ∀ M ≥ M₀, ∀ H : ℕ, M^2 < H → H ≤ 4^M →
    ∃ err : ℝ, err ≤ H ∧
      2*err+log ((1-exp (-(r/2)))⁻¹)+log 2 ≤ (r/2-e*ρ)*((M^2:ℕ):ℝ) ∧
      (lossPower ctl d:ℝ) ≤ r/2*(2+H) ∧ (lossPower ctl d:ℝ)*log (2+H) ≤ err ∧
      ∀ N : ℕ, N+1 ≤ (2+H)^2 →
        let n := d*(ctl.k+1)*(4*M+1)
        n*log ctl.D+(e-η)*(log (N+1:ℝ)+n*log ((ctl.D:ℝ)*ctl.B)) ≤ err := by
  let k := (lossPower ctl d:ℝ)
  let A := log ctl.D
  let B := log ((ctl.D:ℝ)*ctl.B)
  let l := ((d*(ctl.k+1):ℕ):ℝ)
  let c := 3*k+l*5*A+e*(6+l*5*B)
  let q := log ((1-exp (-(r/2)))⁻¹)+log 2
  have p := ctl.pos
  have b := ctl.base
  have pa : 0 ≤ A := log_nonneg (by exact_mod_cast p)
  have pb : 0 ≤ B := log_nonneg (one_le_mul_of_one_le_of_one_le (by exact_mod_cast p) (by linarith))
  have pl : 0 ≤ l := by unfold l; positivity
  have pk : 0 ≤ k := by unfold k; positivity
  obtain ⟨i,hi⟩ := linearRoom (a:=c) (by norm_num : (0:ℝ)<1)
  obtain ⟨j,hj⟩ := linearRoom (a:=2*c+|q|) (sub_pos.mpr gap)
  obtain ⟨t,ht⟩ := linearRoom (a:=k) (by linarith : 0 < r/2)
  refine ⟨i+j+t+1,?_⟩
  intro M hm H gh hi'
  have pm : (1:ℝ) ≤ M := by exact_mod_cast (show 1 ≤ M by omega)
  have lt : ((M^2:ℕ):ℝ) < H := by exact_mod_cast gh
  refine ⟨c*M,?_,?_,?_,?_,?_⟩
  · linarith [hi M (by omega)]
  · change 2*(c*M)+_+_ ≤ _
    have w := hj M (by omega)
    have g : q ≤ |q| * M := (le_abs_self q).trans (le_mul_of_one_le_right (abs_nonneg _) pm)
    unfold q at *
    linarith
  · change k ≤ _
    nlinarith [ht M (by omega)]
  · change k*_ ≤ _
    apply (mul_le_mul_of_nonneg_left (logScale (by omega) hi') pk).trans
    rw [← mul_assoc,mul_comm k]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    unfold c
    exact (le_add_of_nonneg_right (by positivity : 0 ≤ l*5*A)).trans (le_add_of_nonneg_right (by positivity))
  intro N hn n
  have top := (countScale (by omega) hi' hn).1
  have low : 0 ≤ log (N+1:ℝ) := log_nonneg (by linarith)
  have le : (n:ℝ) ≤ l*5*M := by
    unfold n
    rw [Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_mul (4:ℕ)]
    change l*((4:ℝ)*M+1) ≤ _
    nlinarith
  change n*A+(e-η)*(log (N+1:ℝ)+n*B) ≤ _
  have u := mul_le_mul_of_nonneg_right le pa
  have v := mul_le_mul_of_nonneg_right le pb
  have z := mul_le_mul_of_nonneg_left (add_le_add top v) pe
  have g : 0 ≤ η*(log (N+1:ℝ)+n*B) := by positivity
  unfold c
  linarith [show 0 ≤ k*M by positivity]
