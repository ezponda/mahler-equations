import ArticleOne.I4ContactoThreshold
open ArticleI Finset Real NumberField MvPolynomial
open scoped Classical
namespace I4Contacto
noncomputable section
variable {F : Type*} [NormedField F] {I : Type} [Fintype I] {S : Alphabet}
    {hs : PrimeSet S} {f : I → Series} {a : ∀ i, PrefixData S (f i)}
    {φ : K →+* F} {α : K} {y : I → F} {R : MvPolynomial I K} {d J H M : ℕ}
variable (L : IntermediateField ℚ K) [NumberField L] {u : ℕ}
lemma gridBoundEq (t : Finset (I →₀ ℕ)) {n n' : ℕ}
    (h : Fintype.card (Grid L t) = n) (h' : Fintype.card (Grid L t) = n') :
    Classical.choose (gridCoordinates L t h) = Classical.choose (gridCoordinates L t h') := by
  have he := h.symm.trans h'
  cases he
  rfl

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
