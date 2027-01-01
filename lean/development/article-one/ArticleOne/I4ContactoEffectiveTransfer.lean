import ArticleOne.I4ContactoEffectivePoint
namespace I4Contacto.Effective

/- Adaptación de I4ContactoError al corte por filas completas. -/
open ArticleI Finset Real
open scoped Classical
noncomputable section
variable {S : Alphabet} {I : Type} {hs : PrimeSet S} {f : I → Series} {a : ∀ i, Data S (f i)}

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

end

/- Adaptación de I4ContactoMargin al corte por filas completas. -/
open ArticleI Finset Real NumberField MvPolynomial
open scoped Classical
noncomputable section
variable {F : Type*} [NormedField F] {I : Type} [Fintype I] {S : Alphabet}
    {hs : PrimeSet S} {f : I → Series} {a : ∀ i, Data S (f i)}
    {φ : K →+* F} {α : K} {y : I → F} {R : MvPolynomial I K} {d J H M : ℕ}
variable (L : IntermediateField ℚ K) [NumberField L] {u : ℕ}
set_option maxHeartbeats 1500000 in
theorem scaleBudgetOfMargin (ctl : CutControl hs a) (eq : ctl.L=L)
    {Z ρ c r η : ℝ} (pz:1≤Z) (pr:0≤ρ) (pos:0<r) (kind:η=0∨η=1)
    (ext : Extension φ L η) (norm:‖φ α‖=exp (-r)) (y:I→F)
    (gap : (Module.finrank ℚ L:ℝ)*ρ < r/2)
    (du:u≤d) (J : ℕ)
    (margin : (Module.finrank ℚ L:ℝ)*(priceRate Z ρ+2)*(1-(dimAt I (d-u):ℝ)/dimAt I d)<ρ*c) :
    ∃ k C : ℝ, 1 ≤ k ∧ 0 ≤ C ∧ ∃ M₁ : ℕ, ∀ M ≥ M₁, ∀ H : ℕ, M^2 < H → H ≤ 4^M →
    ∀ E : List ℤ, (∀ j∈E,0≤j∧j≤H) → E.Nodup →
    c*H ≤ ((M^2:ℕ):ℝ)*E.length →
    Shifts f (sectionCut hs a H M) E d (J*H) (M^2) →
    ∀ R : MvPolynomial I K, R.totalDegree ≤ u → ∀ h:ℝ, 0≤h → k*h≤H → IntegralHouse L R (exp h) →
    ∃ b : ScaleBudget L φ α y R ctl Z d J H M, b.p.rate J ≤ C := by
  let e := Module.finrank ℚ L
  let D := dimAt I d
  let m := e*dimAt I (d-u)
  have gd : Fintype.card (Grid L (simplex I d)) = e*D := by rw [gridCard,simplexCard]
  let C₀ := Classical.choose (gridCoordinates L (simplex I d) gd)
  have cp := (Classical.choose_spec (gridCoordinates L (simplex I d) gd)).1
  obtain ⟨W,pw,wb⟩ := finiteUpper (univ : Finset (IB L × (L →ₐ[ℚ] ℂ))) (fun i => ‖i.2 (integralBasis L i.1)‖)
  obtain ⟨Y,py,yb⟩ := finiteUpper (univ : Finset (Grid L (simplex I (d-u)))) (fun i => ‖eval₂Hom φ y (gridTerm L _ i)‖)
  obtain ⟨k,pk,m₁,ma⟩ := uniformMargin margin
  obtain ⟨m₂,er⟩ := errorRoom ctl d pos (Nat.cast_nonneg e) (show 0≤η by rcases kind with h|h <;> simp [h]) gap
  obtain ⟨m₃,mc⟩ := eventualCap C₀
  obtain ⟨m₄,mw⟩ := eventualCap W
  obtain ⟨m₅,mm⟩ := eventualCap m
  obtain ⟨m₆,co⟩ := cofactorCost (m:=m) py Z ρ
  have lz := log_nonneg pz
  have l2 := log_nonneg (by norm_num : (1:ℝ)≤2)
  have pb : 0 ≤ priceRate Z ρ+3 := by unfold priceRate; linarith
  refine ⟨k,log Z+r*J+e*ρ+1+log 2+(priceRate Z ρ+3),pk,by positivity,
    m₁+m₂+m₃+m₄+m₅+m₆+D+2*(J+1)+1,?_⟩
  intro M hm H gh hi E ran nd density shifts R deg h ph big house
  have pm : 0 < M := by omega
  have mh : M ≤ H := by nlinarith
  have level : 2*(J+1) ≤ H := by omega
  have count : E.length*D+1 ≤ (2+H)^2 := by
    nlinarith [Nat.mul_le_mul (centresCount E ran nd) (show D ≤ H by omega)]
  have pd : 0 < D := Nat.choose_pos (Nat.le_add_left _ _)
  have dense : c*H*D ≤ ((M^2:ℕ):ℝ)*((E.length*D:ℕ):ℝ) := by
    rw [Nat.cast_mul,← mul_assoc]
    exact mul_le_mul_of_nonneg_right density (Nat.cast_nonneg D)
  obtain ⟨p,pe,pD,pF,fit⟩ := makePrices pz pr pm gh ph cp pw pd dense
    (ma M (by omega) H gh h big) (countScale pm hi count).2 (mm M (by omega))
    (mc M (by omega)) (mw M (by omega))
  obtain ⟨err,small,room,large,lc,loss⟩ := er M (by omega) H gh hi
  let p₀ : LocalCosts H (M^2) := ⟨r,e,ρ,η,err,log Z,priceRate Z ρ+3,pos,Nat.cast_nonneg _,pr,kind,room,small,lz,pb⟩
  refine ⟨⟨gh,hi,E,ran,nd,shifts,p₀,norm,?_,?_,_,_,u,deg,du,p,pe.symm,?_,pD.symm,pF.symm,
    Nat.floor_le (exp_pos _).le,?_,exp h,W,(exp_pos _).le,pw,house,fun i σ => wb (i,σ) (mem_univ _),
    ?_,Y,fun i => yb i (mem_univ _),co H (by omega),count,level,4*M+1,scaleHigh level hi,
    loss _ count,large,lc⟩,le_rfl⟩
  · change Extension φ ctl.L η
    rw [eq]; exact ext
  · change (Module.finrank ℚ ctl.L:ℝ) = (Module.finrank ℚ L:ℝ)
    rw [eq]
  · exact congrArg Nat.cast pe
  · change Z^H ≤ exp (log Z*H)
    rw [mul_comm,exp_nat_mul,exp_log (by linarith : 0 < Z)]
  · intro h'
    simp only [gridBoundEq L _ h' gd]
    exact fit

end

/- Adaptación de I4ContactoTransfer51 al corte por filas completas. -/
open ArticleI Finset Real NumberField MvPolynomial
open scoped Classical
noncomputable section
variable {F : Type*} [NormedField F] [CompleteSpace F] {I : Type} [Fintype I]
    {S : Alphabet} {f : I → Series} {α : K} {y : I → F}

def Available51 (hs : PrimeSet S) (a : ∀ i, Data S (f i)) (d J M₀ : ℕ) (c : ℝ) (H : ℕ) :=
  ∃ M ≥ M₀, M^2 < H ∧ H ≤ 4^M ∧ ∃ E : List ℤ, (∀ j∈E,0≤j∧j≤H) ∧ E.Nodup ∧
    c*H ≤ ((M^2:ℕ):ℝ)*E.length ∧ Nonempty (Shifts f (sectionCut hs a H M) E d (J*H) (M^2))

theorem transfer51 (hs : PrimeSet S) (sol : ∀ i, SolutionOn S (f i))
    (li : LinearIndependent K (cl ∘ f)) (φ : K →+* F) {r : ℝ} (pos : 0 < r)
    (norm : ‖φ α‖ = exp (-r)) (vals : ∀ i, HasSum (placeTerm φ (φ α) (f i)) (y i))
    (a : ∀ i, Data S (f i)) :
    ∃ s : Constants, ∀ (L : IntermediateField ℚ K) [NumberField L], (s : Set K) ⊆ L →
    ∀ η : ℝ, η = 0 ∨ η = 1 → Extension φ L η →
    ∀ ρ : ℝ, 0 ≤ ρ → (Module.finrank ℚ L:ℝ)*ρ < r/2 →
    ∃ A : ℝ, 0 ≤ A ∧ ∀ d : ℕ, ∃ J₀ : ℕ, ∀ J ≥ J₀, ∀ u ≤ d, ∀ c : ℝ,
      (Module.finrank ℚ L:ℝ)*(A+2)*(1-(dimAt I (d-u):ℝ)/dimAt I d)<ρ*c →
      ∃ k C : ℝ, 1 ≤ k ∧ 0 < C ∧ ∃ M₁ : ℕ, Bound51 L φ y u k C (Available51 hs a d J M₁ c) := by
  have lt : ‖φ α‖ < 1 := by rw [norm, exp_lt_one_iff]; linarith
  obtain ⟨s,t⟩ := pointTransfer hs sol li φ lt vals a
  refine ⟨s,?_⟩
  intro L inst sub η kind ext ρ pr gap
  obtain ⟨ctl,Z,eq,pz,all⟩ := t L sub
  refine ⟨priceRate Z ρ,add_nonneg (log_nonneg pz) pr,?_⟩
  intro d
  obtain ⟨J₀,M₀,j⟩ := all d
  refine ⟨J₀,?_⟩
  intro J hj u du c margin
  obtain ⟨k,C,pk,pc,m,budget⟩ := scaleBudgetOfMargin L ctl eq pz pr pos kind ext norm y gap du J margin
  refine ⟨k,C+1,pk,by linarith,M₀+m,?_⟩
  rintro H ⟨M,hm,gh,hi,E,ran,nd,density,⟨sh⟩⟩ R nz deg h ph big house
  obtain ⟨b,rate⟩ := budget M (by omega) H gh hi E ran nd density sh R deg h ph big house
  exact le_trans (exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right
    (rate.trans (show C ≤ C+1 by linarith)) (Nat.cast_nonneg H)))) ((j J hj).2 M (by omega) H R b nz)

end
