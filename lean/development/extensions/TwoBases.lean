import StableI.FaceLocalBound

/-!
# Coprime bases in Article I, Corollary 8.3

The angular construction for coprime integers is used with no extra rays.
The explicit divisor witnesses replace two prime valuations. The rest of
the argument follows StableI.Face.Chain, ChainFinal and FaceLocalBound in
958d4b5, specialized to this support hypothesis. The passage from the
denominator cone to a support bound is a separate step.
-/

open ArticleI ArticleI.Manuscript I4Contacto I4Contacto.Angles Real Finset Filter
  NumberField MvPolynomial
open scoped Classical

namespace BetaI.TwoBases
noncomputable section

def Support (p q : ℕ) (loss : ℝ) (allow : ℕ → Prop) : Prop :=
  ∀ t : ℕ, allow t → ∃ u v : ℕ, p^u ∣ t ∧ q^v ∣ t ∧
    (t:ℝ) ≤ (p:ℝ)^u*(q:ℝ)^v*exp loss

theorem supportOfTranslates {p q C : ℕ} (hC : 0 < C) {allow : ℕ → Prop}
    (h : ∀ t, allow t → ∃ w u v : ℕ, w ≤ C ∧ t = w * p^u * q^v) :
    Support p q (log C) allow := by
  intro t ht
  obtain ⟨w,u,v,hw,rfl⟩ := h t ht
  refine ⟨u,v,dvd_mul_of_dvd_left (dvd_mul_left _ _) _,dvd_mul_left _ _,?_⟩
  rw [exp_log (by positivity)]
  have l : w * p^u * q^v ≤ p^u * q^v * C := by
    calc
      _ = p^u * q^v * w := by ac_rfl
      _ ≤ _ := Nat.mul_le_mul_left _ hw
  exact_mod_cast l

/-- A rational cone condition on the numerical dilation indices.
The exponent clearing denominators may depend on the index. -/
def Cone (p q C : ℕ) (allow : ℕ → Prop) : Prop :=
  ∀ t, allow t → ∃ w m r s : ℕ, w ≤ C ∧ m ≠ 0 ∧ t^m = w^m * p^r * q^s

theorem supportOfCone {p q C : ℕ} (hp : 1 < p) (hq : 1 < q) (hC : 0 < C)
    {allow : ℕ → Prop} (h : Cone p q C allow) :
    Support p q (log ((C*p*q : ℕ) : ℝ)) allow := by
  intro t ht
  obtain ⟨w,m,r,s,hw,hm,eq⟩ := h t ht
  have pm : 0 < m := Nat.pos_of_ne_zero hm
  have pp : 0 < p := by omega
  have pq : 0 < q := by omega
  refine ⟨r / m,s / m,?_,?_,?_⟩
  · rw [← Nat.pow_dvd_pow_iff hm,eq,← pow_mul]
    exact dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_right (pow_dvd_pow p (Nat.div_mul_le_self r m)) _) _
  · rw [← Nat.pow_dvd_pow_iff hm,eq,← pow_mul]
    exact dvd_mul_of_dvd_right (pow_dvd_pow q (Nat.div_mul_le_self s m)) _
  · have step (a : ℕ) : a ≤ (a / m + 1) * m := by
      rw [Nat.add_mul,one_mul]
      have hmod := Nat.mod_add_div a m
      have hr := Nat.mod_lt a pm
      rw [Nat.mul_comm m] at hmod
      omega
    have est : t ≤ p^(r/m) * q^(s/m) * (C*p*q) := by
      apply le_of_pow_le_pow_left₀ hm (Nat.zero_le _)
      calc
        t^m = w^m * p^r * q^s := eq
        _ ≤ C^m * p^((r/m+1)*m) * q^((s/m+1)*m) :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left hw _)
            (Nat.pow_le_pow_right pp (step r))) (Nat.pow_le_pow_right pq (step s))
        _ = (p^(r/m) * q^(s/m) * (C*p*q))^m := by
          rw [pow_mul,pow_mul,pow_succ,pow_succ]
          simp only [mul_pow]
          ring
    rw [exp_log (by positivity)]
    exact_mod_cast est

theorem cofactorEdge {p q t M s P m e : ℕ} (hp : 1 < p) (hq : 1 < q)
    (ht : 0 < t) (pM : 1 ≤ M) (D : Finset ℕ) {loss : ℝ}
    (cut : faceHeight q m M P e/(M:ℝ)^s ≤ (t:ℝ))
    {u v : ℕ} (du : p^u ∣ t) (dv : q^v ∣ t)
    (cofactor : (t:ℝ) ≤ (p:ℝ)^u*(q:ℝ)^v*exp loss) :
    edgeDivisor p q m D (((P+s:ℕ):ℝ)*log M+loss) t := by
  refine Or.inl ⟨u,v,du,dv,?_⟩
  have pm : 0 < M := by omega
  have qm := faceHeightPos (show 0 < q by omega) pm (m:=m) (P:=P) (e:=e)
  have a := log_le_log (div_pos qm (by positivity)) cut
  have b := log_le_log (show (0:ℝ) < t by positivity) cofactor
  rw [log_div qm.ne' (by positivity),log_pow,faceHeightLog (show 0 < q by omega) pm] at a
  have pp : (0:ℝ) < p := Nat.cast_pos.mpr (show 0 < p by omega)
  have pq : (0:ℝ) < q := Nat.cast_pos.mpr (show 0 < q by omega)
  rw [log_mul (by positivity) (exp_pos loss).ne',log_mul (by positivity) (by positivity),
    log_pow,log_pow,log_exp] at b
  push_cast
  have z : 0 ≤ (e:ℝ)*log M :=
    mul_nonneg (Nat.cast_nonneg _) (log_nonneg (by exact_mod_cast pM))
  nlinarith only [a,b,z]

theorem effectiveFaceAngles {S : Alphabet} {I : Type} {f : I → Series}
    (hs : PrimeSet S)
    {p q : ℕ} (hp : 1 < p) (hq : 1 < q) (cop : p.Coprime q)
    {loss : ℝ} (a : ∀ i, Effective.Data S (f i))
    (cover : Support p q loss (Effective.support a))
    (J : ℕ) {N : ℝ} (pN : 0 ≤ N) :
    ∃ W > 0, ∀ᶠ M : ℕ in atTop, ∃ (H : ℕ) (T : Finset ℕ),
      M^2 < H ∧ H ≤ 4^M ∧ (M:ℝ)-1 ≤ log H ∧ log H ≤ M+W*(log M)^exponent ∧
      ⌈N*log M⌉₊ < T.card ∧ ∃ φ : ↥T → ℝ,
      (∀ a, admissible (M^3) (1/(M:ℝ)^40) (φ a)) ∧
      ∀ n ∈ multipleSet S H M J (Effective.support a),
        ∃ bad : Finset ↥T, bad.card ≤ 1 ∧ ∀ i ∉ bad, near (φ i) n (J/(M:ℝ)^52) := by
  let s := Fintype.card S+2
  obtain ⟨P,E,W,w,supply⟩ := StableI.Face.faceAngleSupplyWithAbscissae hs
    StableI.Face.elementaryRayMultipliers (show Empty → Expn S from fun i => nomatch i)
    (by intro i; cases i) (by intro i; cases i) (by intro i; cases i)
    cop hp hq (s+1) J (loss:=loss) pN
  refine ⟨W,w,?_⟩
  filter_upwards [supply,roundedFaceWindow (B:=W) (r:=exponent),
    eventually_ge_atTop (2:ℕ)] with M supply rounding pm
  obtain ⟨m,j,T₀,T,hj,sub,count,abscissa,h₁,h₂,φ,adm,test⟩ := supply
  let H := faceHeight q m M P (E j)
  have pH : 0 < H := faceHeightPos (show 0 < q by omega) (by omega)
  obtain ⟨Htwo,hlo,hhi,l,u⟩ := rounding pH h₁ h₂
  refine ⟨⌊H⌋₊,T,hlo,hhi,l,u,count,φ,adm,?_⟩
  rintro n ⟨_,hn,t,_,supp,cut,dv⟩
  have cut' : H/(M:ℝ)^(s+1) ≤ t := floorSupport Htwo pm cut
  have tp : 0 < t := by
    have q : (0:ℝ) < H/(M:ℝ)^(s+1) := by positivity
    exact_mod_cast q.trans_le cut'
  have hn' : (n:ℝ) ≤ J*H := by
    exact (show (n:ℝ) ≤ J*(⌊H⌋₊:ℝ) by exact_mod_cast hn).trans
      (mul_le_mul_of_nonneg_left (Nat.floor_le pH.le) (Nat.cast_nonneg J))
  refine test t n dv hn' ?_
  obtain ⟨u',v',du,dv',cof⟩ := cover t supp
  exact Or.inl (BetaI.TwoBases.cofactorEdge hp hq tp (by omega) T₀ cut' du dv' cof)

set_option maxHeartbeats 900000 in
theorem faceAvailableOfScore {S : Alphabet} {I : Type} {f : I → Series}
    (hs : PrimeSet S) (sol : ∀ i, SolutionOn S (f i))
    {p q : ℕ} (hp : 1 < p) (hq : 1 < q) (cop : p.Coprime q)
    {loss : ℝ} (a : ∀ i, Effective.Data S (f i))
    (cover : Support p q loss (Effective.support a))
    (d J M₀ : ℕ) (score : ScoreSamplingPrinciple d) :
    ∃ (B : ℝ) (start : ℕ), 0 ≤ B ∧ ∀ m : ℕ, start ≤ m →
      ∃ H, Effective.Available51 hs a d J M₀ (1/16) H ∧ 0 < H ∧
        (m:ℝ) ≤ log H ∧ log H ≤ m+B*(log m)^exponent := by
  let N := 2*(10^10:ℝ)*(d:ℝ)^2
  let K := N+1
  have pN : 0 ≤ N := by unfold N; positivity
  have pK : 0 ≤ K := by unfold K; positivity
  obtain ⟨W,w,h⟩ := BetaI.TwoBases.effectiveFaceAngles hs hp hq cop a cover J pN
  have ev : ∀ᶠ M : ℕ in atTop, ∃ H, Effective.Available51 hs a d J M₀ (1/16) H ∧ 0 < H ∧
      (M:ℝ)-1 ≤ log H ∧ log H ≤ M+W*(log M)^exponent := by
    filter_upwards [h,score,eventually_ge_atTop (max 1 M₀),
      eventually_ge_atTop ⌈2400*K*d*J⌉₊,eventually_ge_atTop (4*d*J)] with M h hm m₀ big enough
    obtain ⟨H,T,lo,hi,low,high,t,θ,adm,test⟩ := h
    have pm : 0 < M := lt_of_lt_of_le Nat.zero_lt_one ((le_max_left _ _).trans m₀)
    have o : 1 ≤ (M:ℝ) := by exact_mod_cast pm
    have p : 0 < (M:ℝ) := Nat.cast_pos.mpr pm
    have eq : scoreCount M d = ⌈N*log M⌉₊ := by
      unfold scoreCount N
      rw [log_pow]
      congr 1
      push_cast
      ring
    obtain ⟨T',sub,sz⟩ := exists_subset_card_eq ((eq.trans_le t.le) : scoreCount M d ≤ T.card)
    let θ' (i : ↥T') := θ ⟨i.val,sub i.property⟩
    have adm' (i : ↥T') := adm ⟨i.val,sub i.property⟩
    have tails := hm T' θ' sz adm'
    have r := (Nat.le_ceil (2400*K*d*J)).trans (Nat.cast_le.mpr big)
    have room := r.trans (show (M:ℝ) ≤ (M:ℝ)^3 by
      have g := pow_le_pow_right₀ o (show 1 ≤ (3:ℕ) by decide)
      simpa only [pow_one] using g)
    have range : (Fintype.card ↥T':ℝ) ≤ K*M := by
      rw [Fintype.card_coe,sz,eq]
      have h := (Nat.ceil_lt_add_one (mul_nonneg pN (log_nonneg o))).le
      have le := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos p) pN
      unfold K
      nlinarith only [h,le,pN,o]
    have small : (d:ℝ)*(J/(M:ℝ)^8) ≤ 1/4 := by
      rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
      have g := pow_le_pow_right₀ o (show 1 ≤ (8:ℕ) by decide)
      rw [pow_one] at g
      have g' : (4:ℝ)*d*J ≤ M := by exact_mod_cast enough
      linarith only [g'.trans g]
    have avail := scoreFromPhaseLaw hs sol a ((le_max_right _ _).trans m₀) pm lo hi θ'
      tails small pK range room (fun n hn => restrictAngleTests sub θ (test n hn))
    exact ⟨H,avail,(Nat.zero_le _).trans_lt lo,low,high⟩
  have logBig := (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually
    (eventually_ge_atTop (1:ℝ))
  have ev' : ∀ᶠ m : ℕ in atTop, 2 ≤ m ∧ 1 ≤ log (m:ℝ) ∧
      ∃ H, Effective.Available51 hs a d J M₀ (1/16) H ∧ 0 < H ∧
        ((m+1:ℕ):ℝ)-1 ≤ log H ∧ log H ≤ (m+1:ℕ)+W*(log ((m+1:ℕ):ℝ))^exponent := by
    have e := (tendsto_add_atTop_nat 1).eventually ev
    filter_upwards [eventually_ge_atTop (2:ℕ),logBig,e] with m h₁ h₂ h₃
    exact ⟨h₁,h₂,h₃⟩
  obtain ⟨start,hstart⟩ := eventually_atTop.mp ev'
  have pe : 0 ≤ exponent := by unfold exponent; have h := betaPos; positivity
  refine ⟨1+W*2^exponent,start,by positivity,?_⟩
  intro m hm
  obtain ⟨small,logm,H,avail,pH,lo,hi⟩ := hstart m hm
  exact ⟨H,avail,pH,shiftedFaceWindow w.le pe small logm lo hi⟩

theorem faceLocalHouseOfScore {F : Type*} [NormedField F] [CompleteSpace F]
    {I : Type} [Fintype I] {S : Alphabet} {f : I → Series} {α : K}
    (hs : PrimeSet S) (sol : ∀ i, SolutionOn S (f i))
    (li : LinearIndependent K (cl ∘ f)) (φ : K →+* F) (nz : α ≠ 0) (lt : ‖φ α‖ < 1)
    {p q : ℕ} (hp : 1 < p) (hq : 1 < q) (cop : p.Coprime q)
    {loss : ℝ} (a : ∀ i, Effective.Data S (f i))
    (cover : Support p q loss (Effective.support a))
    (score : ∀ d : ℕ, 0 < d → ScoreSamplingPrinciple d) :
    ∃ s : Constants, ∀ (L : IntermediateField ℚ K) [NumberField L], (s : Set K) ⊆ L →
    ∀ η : ℝ, η = 0 ∨ η = 1 → Extension φ L η → ∀ u : ℕ,
    ∃ C₁ C₂ h₀ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∀ (P : MvPolynomial I K) (h : ℝ),
      P ≠ 0 → P.totalDegree ≤ u → h₀ ≤ h → IntegralHouse L P (exp h) →
      exp (-(C₁*h*exp (C₂*(log (log h))^exponent))) ≤
        ‖eval₂Hom φ (values51 φ α f) P‖ := by
  have p := norm_pos_iff.mpr ((map_ne_zero_iff φ φ.injective).mpr nz)
  have r := neg_pos.mpr (log_neg p lt)
  obtain ⟨s,t⟩ := Effective.transfer51 hs sol li φ r (by rw [neg_neg,exp_log p])
    (hasValues51 hs sol φ lt) a
  refine ⟨s,?_⟩
  intro L inst sub η kind ext u
  let e : ℝ := Module.finrank ℚ L
  let ρ := -log ‖φ α‖/(4*(e+1))
  have pe : 0 ≤ e := Nat.cast_nonneg _
  have pr : 0 < ρ := div_pos r (by positivity)
  have gap : e*ρ < -log ‖φ α‖/2 := by
    unfold ρ
    rw [← mul_div_assoc,div_lt_iff₀ (by positivity)]
    nlinarith
  obtain ⟨A,pa,b⟩ := t L sub η kind ext ρ pr.le gap
  let v := max u 1
  obtain ⟨d,dv,fit⟩ := Effective.chooseDegree I v
    (show 0 ≤ e*(A+2) by positivity) (show 0 < ρ*(1/16:ℝ) by positivity)
  have pd : 0 < d := zero_lt_one.trans_le ((le_max_right _ _).trans dv)
  obtain ⟨J,g⟩ := b d
  obtain ⟨k,C,pk,CC,M₀,h⟩ := g J le_rfl v dv (1/16) fit
  obtain ⟨B,start,pB,w⟩ := BetaI.TwoBases.faceAvailableOfScore hs sol hp hq cop a cover
    d J M₀ (score d pd)
  have w' (m : ℕ) (hm : start ≤ m) :
      ∃ H, Effective.Available51 hs a d J M₀ (1/16) H ∧ 0 < H ∧
        (m:ℝ) ≤ log H ∧ log H ≤ m+(B+1)*(log m)^exponent := by
    obtain ⟨H,ha,pH,lo,hi⟩ := w m hm
    exact ⟨H,ha,pH,lo,hi.trans (by nlinarith [rpow_nonneg (log_natCast_nonneg m) exponent])⟩
  have lk := log_nonneg pk
  have kp : 0 < k := by linarith
  have pexp : 0 ≤ exponent := by unfold exponent; have h := betaPos; positivity
  refine ⟨C*k*exp 1,(B+1)*2^exponent,exp (log k+start+3),by positivity,by positivity,?_⟩
  intro P height ne deg big house
  have hp := (exp_pos _).trans_le big
  have l := (le_log_iff_exp_le hp).mpr big
  have l' : log 2 ≤ log (log height) :=
    log_le_log (by norm_num) (by linarith [Nat.cast_nonneg (α:=ℝ) start])
  have th : start ≤ ⌈log (k*height)⌉₊ := by
    rw [log_mul kp.ne' hp.ne']
    exact_mod_cast (show (start:ℝ) ≤ (⌈log k + log height⌉₊:ℝ) from
      le_trans (by linarith : (start:ℝ) ≤ log k+log height) (Nat.le_ceil _))
  exact h.local51 pk CC (by positivity) pexp w' P ne (deg.trans (le_max_left _ _))
    house hp (by linarith : log k+1 ≤ log height) l' th

theorem faceLocalHouse {F : Type*} [NormedField F] [CompleteSpace F]
    {I : Type} [Fintype I] {S : Alphabet} {f : I → Series} {α : K}
    (hs : PrimeSet S) (sol : ∀ i, SolutionOn S (f i))
    (li : LinearIndependent K (cl ∘ f)) (φ : K →+* F) (nz : α ≠ 0) (lt : ‖φ α‖ < 1)
    {p q : ℕ} (hp : 1 < p) (hq : 1 < q) (cop : p.Coprime q)
    {loss : ℝ} (a : ∀ i, Effective.Data S (f i))
    (cover : Support p q loss (Effective.support a)) :
    ∃ s : Constants, ∀ (L : IntermediateField ℚ K) [NumberField L], (s : Set K) ⊆ L →
    ∀ η : ℝ, η = 0 ∨ η = 1 → Extension φ L η → ∀ u : ℕ,
    ∃ C₁ C₂ h₀ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∀ (P : MvPolynomial I K) (h : ℝ),
      P ≠ 0 → P.totalDegree ≤ u → h₀ ≤ h → IntegralHouse L P (exp h) →
      exp (-(C₁*h*exp (C₂*(log (log h))^exponent))) ≤
        ‖eval₂Hom φ (values51 φ α f) P‖ := by
  exact BetaI.TwoBases.faceLocalHouseOfScore hs sol li φ nz lt hp hq cop a cover
    (fun _ d => scoreSamplingPrinciple d)

variable {S : Alphabet} {I : Type} [Fintype I] {f : I → Series} {α : K}

set_option maxHeartbeats 1500000 in
theorem faceLocalDependent {F : Type} [NormedField F] [CompleteSpace F]
    {I : Type} [Fintype I] {S : Alphabet} {f : I → Series} {α : K}
    (hs : PrimeSet S) (sol : ∀ i, SolutionOn S (f i))
    (φ : K →+* F) (nz : α ≠ 0) (lt : ‖φ α‖ < 1)
    {p q : ℕ} (hp : 1 < p) (hq : 1 < q) (cop : p.Coprime q)
    {loss : ℝ} (a : ∀ i, Effective.Data S (f i))
    (cover : Support p q loss (Effective.support a)) :
    ∃ s : Constants, ∀ (L : IntermediateField ℚ K) [NumberField L], (s : Set K) ⊆ L →
    ∀ η : ℝ, η = 0 ∨ η = 1 → Extension φ L η →
    StableI.Face.Evaluation.RankAndIdeal φ f α (values51 φ α f) ∧ ∀ u : ℕ,
    ∃ C₁ C₂ h₀ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∀ P : MvPolynomial I ℤ,
      MvPolynomial.map (Int.castRingHom K) P ∉ Ideal.span (generators f α) →
      P.totalDegree ≤ u → h₀ ≤ height51 P →
      exp (-(C₁*height51 P*exp (C₂*(log (log (height51 P)))^exponent))) ≤
        ‖eval₂Hom (Int.castRingHom F) (values51 φ α f) P‖ := by
  obtain ⟨B,⟨A⟩⟩ := chooseAffineBasis hs sol φ lt
  let g : ↥B → Series := fun j => f j.val
  let aB : ∀ j, Effective.Data S (g j) := fun j => a j.val
  have covered : Support p q loss (Effective.support aB) := by
    rintro t ⟨j,hj⟩
    exact cover t ⟨j.val,hj⟩
  have li : LinearIndependent K (cl ∘ g) := A.independent
  obtain ⟨s,h⟩ := BetaI.TwoBases.faceLocalHouse hs (fun j : ↥B => sol j.val) li φ nz lt
    hp hq cop aB covered
  refine ⟨insert α (s ∪ A.constants),?_⟩
  intro L field contains η kind ext
  have fieldTransfer : (s : Set K) ⊆ L := fun x hx => contains (mem_insert_of_mem (mem_union_left _ hx))
  have fieldAffine : (A.constants : Set K) ⊆ L := fun x hx => contains (mem_insert_of_mem (mem_union_right _ hx))
  have value := hasValues51 hs sol φ lt
  have absolute := absoluteValues51 hs sol φ lt
  have independent := basisIndependentOfHouse φ (values51 φ α g) L (by
    intro u
    obtain ⟨a₁,a₂,h₀,_,_,bound⟩ := h L fieldTransfer η kind ext u
    refine ⟨h₀,fun P r nz deg above house z => ?_⟩
    have e := bound P r nz deg above house
    rw [z,norm_zero] at e
    exact (not_le_of_gt (exp_pos _)) e)
  refine ⟨StableI.Face.Evaluation.evaluatedRankAndIdeal A φ (values51 φ α f) value absolute independent,?_⟩
  intro u
  obtain ⟨C₁,C₂,h₀,p₁,p₂,bound⟩ := h L fieldTransfer η kind ext u
  obtain ⟨D,W,pD,pW,house⟩ := A.integralHouse L fieldAffine u
  let V := max 1 ‖(D:F)‖
  have pV : 1 ≤ V := le_max_left _ _
  obtain ⟨C₁',C₂',h₀',p₁',p₂',hh,finish⟩ := shiftedFaceBound (h₀:=h₀) p₁ p₂ (log_nonneg pW) pV
  refine ⟨C₁',C₂',h₀',p₁',p₂',?_⟩
  intro P out degree large
  let P₀ := MvPolynomial.map (Int.castRingHom K) P
  let Q := C (D:K)*A.substitute P₀
  have nzD : (D:K) ≠ 0 := by exact_mod_cast pD.ne'
  have nzQ : Q ≠ 0 := mul_ne_zero (C_ne_zero.mpr nzD) (A.substitute_ne_zero out)
  have degreeQ : Q.totalDegree ≤ u := by
    have d := totalDegree_mul (C (D:K)) (A.substitute P₀)
    rw [totalDegree_C,zero_add] at d
    exact d.trans ((A.substituteDegree P₀).trans (AffineClassBasis.mappedIntegerDegree P |>.trans degree))
  have houseQ : IntegralHouse L Q (exp (height51 P+log W)) := by
    rw [exp_add,exp_log (by linarith),mul_comm]
    exact house P degree
  have above : h₀ ≤ height51 P+log W := by
    have e : h₀ ≤ height51 P := hh.trans large
    linarith [log_nonneg pW]
  have z := bound Q _ nzQ degreeQ above houseQ
  have ev := A.evaluatedSubstitute φ (values51 φ α f) value absolute P₀
  change eval₂Hom φ (values51 φ α g) (A.substitute P₀) = _ at ev
  change _ ≤ ‖eval₂Hom φ (values51 φ α g) (C (D:K)*A.substitute P₀)‖ at z
  rw [map_mul,eval₂Hom_C,map_natCast,ev,norm_mul] at z
  have eq : eval₂Hom φ (values51 φ α f) P₀ =
      eval₂Hom (Int.castRingHom F) (values51 φ α f) P := by
    rw [show P₀ = MvPolynomial.map (Int.castRingHom K) P from rfl,eval₂Hom_map_hom,
      show φ.comp (Int.castRingHom K) = Int.castRingHom F from Subsingleton.elim _ _]
  rw [eq] at z
  exact finish _ _ large (z.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)))

theorem specializes (hs : PrimeSet S)
    (sol : ∀ i, SolutionOn S (f i)) (hx : InDisc α)
    {p q : ℕ} (hp : 1 < p) (hq : 1 < q) (cop : p.Coprime q)
    {loss : ℝ} (a : ∀ i, Effective.Data S (f i))
    (cover : Support p q loss (Effective.support a)) :
    Specializes f α := by
  obtain ⟨s,h⟩ := BetaI.TwoBases.faceLocalDependent hs sol embed hx.1 hx.2 hp hq cop a cover
  obtain ⟨L,inst,contains⟩ := I4Contacto.commonField s
  let _ : NumberField L := inst
  obtain ⟨rank,_⟩ := h L contains 1 (Or.inr rfl) (StableI.Face.Evaluation.complex embed L)
  exact ⟨fun i => converges (sol i),values51 embed α f,hasValues51 hs sol embed hx.2,rank⟩

section
variable {E : Type} [Field E] [NumberField E] {I : Type} [Fintype I]

theorem faceLocalFinite {S : Alphabet} {f : I → Series} {α : K}
    (hs : PrimeSet S) (sol : ∀ i, SolutionOn S (f i))
    (v : FinitePlace E) (φ : K →+* I4Descenso.evaluationField (.inr v)) (nz : α ≠ 0) (lt : ‖φ α‖ < 1)
    {p q : ℕ} (hp : 1 < p) (hq : 1 < q) (cop : p.Coprime q)
    {loss : ℝ} (a : ∀ i, Effective.Data S (f i))
    (cover : Support p q loss (Effective.support a)) :
    FaceLocalBound φ f α := by
  obtain ⟨s,h⟩ := BetaI.TwoBases.faceLocalDependent hs sol (finitePowerEmbedding v φ) nz
    (finitePowerContracting v φ lt) hp hq cop a cover
  obtain ⟨L,field,contains⟩ := I4Contacto.commonField s
  obtain ⟨rank,bounds⟩ := h L contains 0 (Or.inl rfl) (finitePowerExtension v φ L)
  refine ⟨finitePowerRankAndIdeal v φ α f rank,fun u => ?_⟩
  obtain ⟨C₁,C₂,h₀,p₁,p₂,bound⟩ := bounds u
  let N : ℝ := Module.finrank ℚ E
  have pN : 0 < N := finitePowerPos
  refine ⟨N*C₁,C₂,h₀,mul_pos pN p₁,p₂,fun P out deg above => ?_⟩
  have hh := finitePowerExpBound v _ _ (bound P out deg above)
  rw [finitePowerEval v φ α f P] at hh
  change exp (-((N*C₁)*height51 P*exp (C₂*(log (log (height51 P)))^exponent))) ≤ _
  rw [show -((N*C₁)*height51 P*exp (C₂*(log (log (height51 P)))^exponent)) =
    -N*(C₁*(height51 P*exp (C₂*(log (log (height51 P)))^exponent))) by ring]
  simpa only [mul_assoc] using hh

end

section
variable {E I : Type} [Field E] [NumberField E] [Fintype I]

theorem faceLocalAtPlace {S : Alphabet} {f : I → Series} {α : K}
    (hs : PrimeSet S) (sol : ∀ i, SolutionOn S (f i))
    (v : I4Descenso.Place E) (φ : K →+* I4Descenso.evaluationField v) (nz : α ≠ 0) (lt : ‖φ α‖ < 1)
    {p q : ℕ} (hp : 1 < p) (hq : 1 < q) (cop : p.Coprime q)
    {loss : ℝ} (a : ∀ i, Effective.Data S (f i))
    (cover : Support p q loss (Effective.support a)) : FaceLocalBound φ f α := by
  cases v with
  | inr w => exact BetaI.TwoBases.faceLocalFinite hs sol w φ nz lt hp hq cop a cover
  | inl w =>
    change K →+* ℂ at φ
    obtain ⟨s,h⟩ := BetaI.TwoBases.faceLocalDependent hs sol φ nz lt hp hq cop a cover
    obtain ⟨L,field,contains⟩ := I4Contacto.commonField s
    exact h L contains 1 (Or.inr rfl) (StableI.Face.Evaluation.complex φ L)

end

/-- Article I, the coprime branch, directly from the translated rational cone.
No primality of the two generating integers is assumed. -/
theorem atPlaceOfCone {E I : Type} [Field E] [NumberField E] [Fintype I]
    {S : Alphabet} {f : I → Series} {α : K} (hs : PrimeSet S)
    (sol : ∀ i, SolutionOn S (f i)) (v : I4Descenso.Place E)
    (φ : K →+* I4Descenso.evaluationField v) (nz : α ≠ 0) (lt : ‖φ α‖ < 1)
    {p q C : ℕ} (hp : 1 < p) (hq : 1 < q) (cop : p.Coprime q) (hC : 0 < C)
    (a : ∀ i, Effective.Data S (f i)) (h : Cone p q C (Effective.support a)) :
    FaceLocalBound φ f α :=
  BetaI.TwoBases.faceLocalAtPlace hs sol v φ nz lt hp hq cop a (supportOfCone hp hq hC h)

/-- Common prime case. Separate divisibility of the powers is enough,
even when the two integer bases have other common factors. -/
theorem frequentPrime {p q l t : ℕ} (hp : 1 < p) (hq : 1 < q) (hl : l.Prime)
    (dl : l ∣ p) (el : l ∣ q) {loss : ℝ} {allow : ℕ → Prop}
    (h : Support p q loss allow) (ht : allow t) (tn : 0 < t) :
    (log l / (log p + log q)) * log t - (log l / (log p + log q)) * loss ≤
      (t.factorization l : ℝ) * log l := by
  obtain ⟨u,v,du,dv,b⟩ := h t ht
  have lu := (hl.pow_dvd_iff_le_factorization tn.ne').mp ((pow_dvd_pow_of_dvd dl u).trans du)
  have lv := (hl.pow_dvd_iff_le_factorization tn.ne').mp ((pow_dvd_pow_of_dvd el v).trans dv)
  have pp : 0 < log p := log_pos (by exact_mod_cast hp)
  have pq : 0 < log q := log_pos (by exact_mod_cast hq)
  have pl : 0 < log l := log_pos (by exact_mod_cast hl.one_lt)
  have eq := log_le_log (show (0:ℝ) < t by positivity) b
  rw [log_mul (by positivity) (exp_pos loss).ne',log_mul (by positivity)
    (by positivity),log_pow,log_pow,log_exp] at eq
  have small : log t - loss ≤ (t.factorization l:ℝ) * (log p + log q) := by
    rw [mul_add]
    apply le_trans (sub_le_iff_le_add.mpr eq)
    exact add_le_add (mul_le_mul_of_nonneg_right (by exact_mod_cast lu) pp.le)
      (mul_le_mul_of_nonneg_right (by exact_mod_cast lv) pq.le)
  rw [← mul_sub]
  refine (mul_le_mul_of_nonneg_left small (by positivity : 0 ≤ log l / (log p + log q))).trans ?_
  have hsum : 0 < log p + log q := by positivity
  exact le_of_eq (by field_simp)

/-- Rank, ideal and local estimate for bounded translates of a rational
two-generator cone. The bases may overlap and may even be equal. -/
theorem coneLocalAtPlace {E I : Type} [Field E] [NumberField E] [Fintype I]
    {S : Alphabet} {f : I → Series} {α : K} (hs : PrimeSet S)
    (sol : ∀ i, SolutionOn S (f i)) (v : I4Descenso.Place E)
    (φ : K →+* I4Descenso.evaluationField v) (nz : α ≠ 0) (lt : ‖φ α‖ < 1)
    {p q C : ℕ} (hp : 1 < p) (hq : 1 < q) (hC : 0 < C)
    (a : ∀ i, Effective.Data S (f i)) (h : Cone p q C (Effective.support a)) :
    FaceLocalBound φ f α := by
  by_cases cop : p.Coprime q
  · exact atPlaceOfCone hs sol v φ nz lt hp hq cop hC a h
  obtain ⟨l,hl,d⟩ := Nat.exists_prime_and_dvd (show p.gcd q ≠ 1 from cop)
  obtain ⟨r,hr,pr⟩ := Nat.exists_infinite_primes (l+1)
  have pp : 0 < log p := log_pos (by exact_mod_cast hp)
  have pq : 0 < log q := log_pos (by exact_mod_cast hq)
  have pl : 0 < log l := log_pos (by exact_mod_cast hl.one_lt)
  let c := log l / (log p + log q)
  have pc : 0 < c := by unfold c; positivity
  let b := log ((C*p*q : ℕ) : ℝ)
  refine StableI.Face.faceLocalAtPlace hs sol v φ nz lt
    (show Empty → Expn S from fun i => nomatch i) (by intro i; cases i)
    (U:=0) (loss:=c*b) hl pr (by omega) pc a ?_
  intro t ht
  by_cases z : t = 0
  · left
    rw [z,Nat.cast_zero]
    positivity
  right
  left
  exact frequentPrime hp hq hl (d.trans (Nat.gcd_dvd_left p q))
    (d.trans (Nat.gcd_dvd_right p q)) (supportOfCone hp hq hC h) ht (Nat.pos_of_ne_zero z)

end
end BetaI.TwoBases
