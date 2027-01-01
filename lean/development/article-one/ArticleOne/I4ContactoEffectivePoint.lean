import ArticleOne.I4ContactoEffectiveField
namespace I4Contacto.Effective

/- Adaptación de I4ContactoPrepare al corte por filas completas. -/
open ArticleI Finset Real MvPolynomial
open scoped Classical
noncomputable section
variable {F : Type*} [NormedField F] {I : Type} [Fintype I] {S : Alphabet}
    {f : I → Series} {α : K}

theorem prepareColumns (hs : PrimeSet S) (φ : K →+* F) (lt : ‖φ α‖ < 1)
    (a : ∀ i, Data S (f i)) :
    ∃ s : Constants, ∀ (L : IntermediateField ℚ K) [NumberField L], (s : Set K) ⊆ L →
      ∃ Z : ℝ, 1 ≤ Z ∧ ∀ d : ℕ, ∃ M₀, ∀ M ≥ M₀, ∀ H, M^2 < H → H ≤ 4^M →
      Nonempty (Cleared L (sectionCut hs a H M) α H d (Z^H)) := by
  obtain ⟨s,C,bd⟩ := commonAtPlace φ hs a lt
  refine ⟨insert α s,?_⟩
  intro L inst sub
  have sm : (s:Set K) ⊆ L := fun i hi => sub (mem_insert_of_mem hi)
  obtain ⟨D,A,p,pa,w⟩ := fieldWeights _ (L:=L) sub
  obtain ⟨x,xe,ix,hx⟩ := w _ _ (Weight.atom α (mem_insert_self _ _))
  rw [pow_one] at ix
  have ax : ScalarHouse L ((D:K)*α) (D*A) := by
    refine ⟨(D:L)*x,?_,ix,?_⟩
    · change L.val ((D:L)*x) = _
      rw [map_mul,map_natCast];exact congrArg _ xe
    intro σ
    rw [map_mul,map_natCast,norm_mul,Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_left (by simpa using hx σ) (by positivity)
  have pd : (1:ℝ) ≤ D := by exact_mod_cast p
  have aa : (D:ℝ) ≤ D*A := by nlinarith
  obtain ⟨B,pb,hh⟩ := prefixHouse (α:=α) (I:=I) sm
  let T := (D:ℝ)*A
  refine ⟨T*(2*B),one_le_mul_of_one_le_of_one_le (pd.trans aa) (by linarith),?_⟩
  intro d
  refine ⟨C*d+d+1,?_⟩
  intro M hm H l u
  have pm : 0 < M := by omega
  obtain ⟨m,c,⟨r⟩⟩ := bd M H pm l.le u
  have room : m*d ≤ H := by
    apply Nat.le_of_mul_le_mul_right _ (pow_pos pm 2)
    calc
      _ = m*M^2*d := by ring
      _ ≤ C*H*d := Nat.mul_le_mul_right _ c
      _ = H*(C*d) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (by nlinarith)
  obtain ⟨q,pq,small,h⟩ := hh r
  have up : T^H*(2*B^m)^d ≤ (T*(2*B))^H := by
    rw [mul_pow T,mul_pow (2:ℝ),mul_pow (2:ℝ),← pow_mul]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (pow_le_pow_right₀ (by norm_num) (by nlinarith : d ≤ H))
      (pow_le_pow_right₀ pb room) (by positivity) (by positivity)) (by unfold T; positivity)
  refine ⟨⟨r.D,r.N,r.equation,r.regular,D^H*q^d,mul_pos (pow_pos p _) (pow_pos pq _),?_,?_⟩⟩
  · push_cast
    exact le_trans (mul_le_mul (pow_le_pow_left₀ (by positivity) aa _)
      (pow_le_pow_left₀ (by positivity) (small.trans (by have := one_le_pow₀ (n:=m) pb; linarith)) _)
      (by positivity) (by positivity)) up
  intro E N ran cells i
  push_cast
  have ch := columnHouse (by positivity) (by positivity) (scalarNat aa) ax (scalarNat small)
    (fun k => (r.N k).eval α / r.D.eval α) h ran cells i
  intro j
  obtain ⟨z,e,iz,hz⟩ := ch j
  exact ⟨z,e,iz,fun σ => (hz σ).trans up⟩

end

/- Adaptación de I4ContactoValues al corte por filas completas. -/
open ArticleI Finset Real Polynomial
open scoped Classical
noncomputable section
variable {F : Type*} [NormedField F] {φ : K →+* F} {α : K} {I : Type} {S : Alphabet}
    {f : I → Series} {y : I → F}

variable [CompleteSpace F]
theorem cutValues (hs : PrimeSet S) (sol : ∀ i, SolutionOn S (f i)) (lt : ‖φ α‖ < 1)
    (a : ∀ i, Data S (f i)) (vals : ∀ i, HasSum (placeTerm φ (φ α) (f i)) (y i))
    {L : IntermediateField ℚ K} {H M d : ℕ} {Z : ℝ} (pm : 0 < M)
    (q : Cleared L (sectionCut hs a H M) α H d Z) (i : I) :
    Absolute φ (φ α) (f i-sectionCut hs a H M i)
      (y i-φ ((q.P i).eval α / q.D.eval α)) := by
  have pw := pow_pos pm (Fintype.card S+2)
  obtain ⟨s,k,h⟩ := growthPrefixes hs (a i)
  have st := convergePlace φ lt (f:=sectionCut hs a H M i) ⟨s,k,h H _ pw⟩
  have b : Absolute φ (φ α) (sectionCut hs a H M i) _ := ⟨st.of_norm.hasSum,st⟩
  have prod := (absolutePolynomial φ α q.D).mul b
  rw [q.eq i] at prod
  have e := prod.1.unique (absolutePolynomial φ α (q.P i)).1
  have nz : φ (q.D.eval α) ≠ 0 := (map_ne_zero_iff _ φ.injective).mpr q.regular
  have v := (eq_div_iff nz).mpr ((mul_comm _ _).trans e)
  constructor
  · rw [map_div₀,← v]
    apply ((vals i).sub b.1).congr_fun
    intro j
    simp [placeTerm,sub_mul]
  obtain ⟨u,l,g⟩ := growthTails (sol i) (a i)
  exact convergePlace φ lt ⟨u,l,g H _ pw⟩

end

/- Adaptación de I4ContactoBudget al corte por filas completas. -/
open ArticleI Finset Real NumberField MvPolynomial
open scoped Classical
noncomputable section
variable {F : Type*} [NormedField F] {I : Type} [Fintype I] {S : Alphabet}
    {hs : PrimeSet S} {f : I → Series} {a : ∀ i, Data S (f i)}
    {φ : K →+* F} {α : K} {y : I → F} {R : MvPolynomial I K} {d J H M : ℕ}

structure ScaleBudget (L : IntermediateField ℚ K) [NumberField L] (φ : K →+* F)
    (α : K) (y : I → F) (R : MvPolynomial I K) (ctl : CutControl hs a)
    (Z : ℝ) (d J H M : ℕ) where
  gap : M^2 < H
  top : H ≤ 4^M
  E : List ℤ
  ran : ∀ x ∈ E, 0 ≤ x ∧ x ≤ H
  nd : E.Nodup
  shifts : Shifts f (sectionCut hs a H M) E d (J*H) (M^2)
  p : LocalCosts H (M^2)
  contract : ‖φ α‖ = exp (-p.r)
  extension : Extension φ ctl.L p.η
  degree : (Module.finrank ℚ ctl.L:ℝ) = p.e
  u : ℕ
  b : ℕ
  r : ℕ
  deg : R.totalDegree ≤ r
  le : r ≤ d
  prices : Prices H (M^2) (E.length*dimAt I d)
    (Module.finrank ℚ L * dimAt I (d-r)) u b p.ρ
  field : Module.finrank ℚ L = prices.e
  fieldDegree : (prices.e:ℝ) = p.e
  dim : dimAt I d = prices.D
  subdim : dimAt I (d-r) = prices.F
  cap : (u:ℝ) ≤ exp (p.ρ*(M^2:ℕ))
  denominator : Z^H ≤ exp (p.A*H)
  B : ℝ
  W : ℝ
  pb : 0 ≤ B
  pw : 0 ≤ W
  right : IntegralHouse L R B
  conjugates : ∀ i, ∀ σ : L →ₐ[ℚ] ℂ, ‖σ (integralBasis L i)‖ ≤ W
  fits : ∀ eq : Fintype.card (Grid L (simplex I d)) = prices.e*prices.D,
    let C := Classical.choose (gridCoordinates L (simplex I d) eq)
    2*(E.length*dimAt I d*u*⌈C*Z^H⌉₊+Module.finrank ℚ L*dimAt I (d-r)*b*⌈C*(B*W)⌉₊)+1 ≤ prices.width
  Y : ℝ
  eval : ∀ i : Grid L (simplex I (d-r)), ‖eval₂Hom φ y (gridTerm L _ i)‖ ≤ Y
  budget : ((Module.finrank ℚ L*dimAt I (d-r):ℕ):ℝ)*(b*Y) ≤ exp (p.B*H)/2
  count : E.length*dimAt I d+1 ≤ (2+H)^2
  level : 2*(J+1) ≤ H
  t : ℕ
  high : J*H < 2^t
  loss : let n := d*(ctl.k+1)*t
         n*log ctl.D+(p.e-p.η)*(log ((E.length*dimAt I d:ℕ)+1:ℝ)+n*log ((ctl.D:ℝ)*ctl.B)) ≤ p.err
  large : ((2+2*⌈(ctl.D:ℝ)*ctl.B⌉₊*(d*(ctl.k+1)):ℕ):ℝ) ≤ p.r/2*(2+H)
  logCost : ((2+2*⌈(ctl.D:ℝ)*ctl.B⌉₊*(d*(ctl.k+1)):ℕ):ℝ)*log (2+H) ≤ p.err

variable [CompleteSpace F] {L : IntermediateField ℚ K} [NumberField L]
    {ctl : CutControl hs a} {Z : ℝ}
theorem makeHouseScale (sol : ∀ i, SolutionOn S (f i)) (lt : ‖φ α‖ < 1)
    (vals : ∀ i, HasSum (placeTerm φ (φ α) (f i)) (y i)) (pm : 0 < M) (pz : 1 ≤ Z)
    (q : Cleared L (sectionCut hs a H M) α H d (Z^H))
    (s : ScaleBudget L φ α y R ctl Z d J H M) :
    ∃ b : HouseScale L φ α y R ctl d J H M, b.p.rate J = s.p.rate J := by
  let cells := allCells I d H s.E s.ran s.nd
  let v := fun k => (q.P k).eval α / q.D.eval α
  refine ⟨⟨s.gap,s.top,s.E,s.ran,s.shifts,v,cutValues hs sol lt a vals pm q,
    s.p,s.contract,s.extension,s.degree,_,_,s.u,s.b,cells,s.prices,s.fieldDegree,s.cap,
    q.Q,q.pos,q.price.trans s.denominator,simplex I d,simplex I (d-s.r),s.field,
    (simplexCard I d).trans s.dim,(simplexCard I _).trans s.subdim,Z^H,s.B,s.W,
    by positivity,s.pb,s.pw,?_,s.right,?_,s.conjugates,s.fits,s.Y,s.eval,s.budget,
    s.count,s.level,s.t,s.high,s.loss,s.large,s.logCost⟩,rfl⟩
  · intro i
    exact ⟨simplexContains _ (columnDegree cells i _ _ _),q.columns s.ran cells i⟩
  intro i
  apply simplexContains
  apply (totalDegree_mul _ _).trans
  have h := (simplexMem _ _).mp i.1.property
  have b : (gridTerm L _ i).totalDegree ≤ d-s.r := (totalDegree_monomial_le _ _).trans h
  exact (Nat.add_le_add s.deg b).trans_eq (Nat.add_sub_of_le s.le)

end

/- Adaptación de I4ContactoPoint al corte por filas completas. -/
open ArticleI Finset Real NumberField MvPolynomial
open scoped Classical
noncomputable section
variable {F : Type*} [NormedField F] [CompleteSpace F] {I : Type} [Fintype I]
    {S : Alphabet} {f : I → Series} {α : K} {y : I → F}

theorem pointTransfer (hs : PrimeSet S) (sol : ∀ i, SolutionOn S (f i))
    (li : LinearIndependent K (cl ∘ f)) (φ : K →+* F) (lt : ‖φ α‖ < 1)
    (vals : ∀ i, HasSum (placeTerm φ (φ α) (f i)) (y i))
    (a : ∀ i, Data S (f i)) :
    ∃ s : Constants, ∀ (L : IntermediateField ℚ K) [NumberField L], (s : Set K) ⊆ L →
    ∃ (ctl : CutControl hs a) (Z : ℝ), ctl.L = L ∧ 1 ≤ Z ∧
      ∀ d : ℕ, ∃ J₀ M₀ : ℕ, ∀ J ≥ J₀,
      GapOrder f d J ∧ ∀ M ≥ M₀, ∀ (H : ℕ) (R : MvPolynomial I K)
        (b : ScaleBudget L φ α y R ctl Z d J H M),
        R ≠ 0 → exp (-(b.p.rate J*H)) ≤ ‖eval₂Hom φ y R‖ := by
  obtain ⟨s,h⟩ := fieldTransfer hs sol li φ lt a
  obtain ⟨u,k⟩ := prepareColumns hs φ lt a
  refine ⟨s ∪ u,?_⟩
  intro L inst sub
  obtain ⟨ctl,e,all⟩ := h L (fun _ m => sub (mem_union_left _ m))
  obtain ⟨Z,p,make⟩ := k L (fun _ m => sub (mem_union_right _ m))
  refine ⟨ctl,Z,e,p,?_⟩
  intro d
  obtain ⟨J₀,M₀,t⟩ := all d
  obtain ⟨m,cut⟩ := make d
  refine ⟨J₀,M₀+m+1,?_⟩
  intro J hj
  refine ⟨(t J hj).1,?_⟩
  intro M hm H R b nz
  obtain ⟨q⟩ := cut M (by omega) H b.gap b.top
  obtain ⟨w,r⟩ := makeHouseScale sol lt vals (by omega) p q b
  rw [← r]
  exact ((t J hj).2 M (by omega) H y R w).2 nz

end
