import StableI.Face.RayMultipliers
import ArticleOne.I4ContactoAngleFaceLocal

/-!
# Upper chain of Theorem 2.8 without the subspace theorem (part 1)

**Generated file. Do not edit.** Produced by `lean/tools/derive_face_chain.py`
from the pinned baseline (commit `f5e36566cd78c1bb2818e6f7aa22e1711920bc04`). Each theorem below is a verbatim
copy of the historical theorem of the same name, with exactly these changes:

* the argument `arith : RationalPadicSubspaceTheorem` is replaced by
  `provider : RayMultiplierSupply`;
* the call of `I4Contacto.Angles.r4RayMultipliers` becomes `provider.apply`;
* `I4Descenso.arithmetic` (the subspace theorem) becomes
  `elementaryRayMultipliers`;
* calls between the copied theorems go to the copies in `StableI.Face`;
* uses of `I4Descenso.Specialization.RankAndIdeal`,
  `I4Contacto.AffineClassBasis.evaluatedRankAndIdeal` and
  `I4Contacto.Extension.complex` go to their verbatim copies in
  `StableI.Face.Evaluation` (see `Evaluation.lean`).

Sources (SHA-256):
* `ArticleOne/I4ContactoAngleFaceSupply.lean` · `faceAngleSupplyWithAbscissae` · `f444cd046c02a8060b89780f26b2b2a52ef3f81d5ed8ea4ade840bd15df7b338`
* `ArticleOne/I4ContactoAngleEffectiveFace.lean` · `effectiveFaceAngles` · `59df84e955fbfd43dbd38e4f73f5c2ef5688d528f08d13cbf0022533bf6fb90e`
* `ArticleOne/I4ContactoAngleFaceAvailable.lean` · `faceAvailableOfScore` · `4c0ed3be8181a762492864486a752e60d85be68466a9571861dad0c48a6472df`
* `ArticleOne/I4ContactoAngleFaceLocalCore.lean` · `faceLocalHouseOfScore` · `6eaa11d8e1ed5e167e69c066fd0fbe9d760d279edf51200be40af1994be70b1e`
* `ArticleOne/I4ContactoAngleFaceLocal.lean` · `faceLocalHouse` · `aa0f49560852c9c139af31bad6e0228bd9a6a392dccf52fe36b66e7b91568f93`
-/

open ArticleI ArticleI.Manuscript I4Contacto I4Contacto.Angles Real Finset Filter
  NumberField MvPolynomial
open scoped Classical

namespace StableI.Face
noncomputable section

/-- Copy of `I4Contacto.Angles.faceAngleSupplyWithAbscissae` from `ArticleOne/I4ContactoAngleFaceSupply.lean`. -/
theorem faceAngleSupplyWithAbscissae {S : Alphabet} {ι : Type} [Fintype ι]
    (hs : PrimeSet S) (provider : RayMultiplierSupply)
    (base : ι → Expn S) (distinct : Function.Injective base)
    (pos : ∀ i, 1 < index S (base i)) (primitive : ∀ i, PrimitiveRay (base i))
    {p q : ℕ} (cop : p.Coprime q) (hp : 1 < p) (hq : 1 < q)
    (s J : ℕ) {N loss : ℝ} (pN : 0 ≤ N) :
    ∃ (P : ℕ) (E : ℕ → ℕ) (W : ℝ), 0 < W ∧ ∀ᶠ M : ℕ in atTop,
      ∃ (m j : ℕ) (T₀ T : Finset ℕ), j ∈ rayScales ι ∧ T ⊆ T₀ ∧ ⌈N*log M⌉₊ < T.card ∧
        (∀ i ∈ T₀, (i:ℝ)*log p ≤ W*(log M)^exponent) ∧
        let H := faceHeight q m M P (E j)
        (M:ℝ) ≤ log H ∧ log H ≤ M+W*(log M)^exponent ∧
        ∃ φ : ↥T → ℝ, (∀ a, admissible (M^3) (1/(M:ℝ)^40) (φ a)) ∧
          ∀ t n : ℕ, t ∣ n → (n:ℝ) ≤ J*H →
            (edgeDivisor p q m T₀ (((P+s:ℕ):ℝ)*log M+loss) t ∨
              ∃ (i : ι) (u k : ℕ), 0 < u ∧ u ≤ M ∧ t = u*index S (base i)^k ∧
                H/(M:ℝ)^s ≤ (t:ℝ)) →
            ∃ bad : Finset ↥T, bad.card ≤ 1 ∧ ∀ a ∉ bad, near (φ a) n (J/(M:ℝ)^52) := by
  let d := s+100
  let f := Fintype.card ι
  let A := 2*d+3
  obtain ⟨E,C,_,Cbig,avenue⟩ :=
    provider.apply (α:=ℕ) hs base distinct pos primitive (d:=d) (by omega)
  let L := (rayScales ι).sup E
  let U := rayDetExponent f L A
  let B := rayErrorExponent C U
  let Λ := B+2*d*f+40
  let P := Λ+L+100
  let κ := ((P+s:ℕ):ℝ)+1
  have pP : 0 ≤ (P:ℝ) := Nat.cast_nonneg _
  have pκ : 0 < κ := by unfold κ; positivity
  have pC : (1:ℝ) ≤ C := by exact_mod_cast (show 1 ≤ C by omega)
  obtain ⟨W,w,initial⟩ := angleSupplyWithAbscissae cop hp hq (L₀:=((P+s:ℕ):ℝ)) (L₁:=loss)
    pκ (show 0 ≤ 2*N+2 by linarith) pC pP (show ((P+s:ℕ):ℝ) < 19*κ by unfold κ; linarith)
  refine ⟨P,E,W+L,by positivity,?_⟩
  have geom := (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually initial
  have logBig := (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually
    (eventually_ge_atTop (1:ℝ))
  have bases : ∀ᶠ M : ℕ in atTop, ∀ i, index S (base i) ≤ M :=
    eventually_all.mpr fun i => eventually_ge_atTop (index S (base i))
  filter_upwards [geom,avenue,logBig,referenceRoom s,bases,eventually_ge_atTop (1:ℕ)] with
    M geom select logM room bases pM
  change 1 ≤ log (M:ℝ) at logM
  have Mpos : 0 < M := by omega
  have qpos : 0 < q := by omega
  obtain ⟨m,ml,mu,T₀,many,abscissa,θ₀,adm,edges⟩ := geom
  let θ (a : ℕ) := if h : a ∈ T₀ then θ₀ ⟨a,h⟩ else 0
  have ad (a : ℕ) (ha : a ∈ T₀) := initialNat Mpos (adm ⟨a,ha⟩)
  let X := faceHeight q m M P 0/(M:ℝ)^(s+1)
  have pX : 1 ≤ X := faceNormalRoom qpos Mpos ml room
  have non : T₀.Nonempty := card_pos.mp ((Nat.zero_le _).trans_lt many)
  obtain ⟨j,hj,out⟩ := select T₀ θ non pX (fun a ha => by simpa [θ,ha] using ad a ha)
  let H := faceHeight q m M P (E j)
  let b (i : ι) := index S (base i)
  let R (i : ι) := rayPower (b i) (X*(M:ℝ)^E j)
  have rEq (i : ι) : R i = rayPower (b i) (H/(M:ℝ)^(s+1)) := by
    unfold R X H faceHeight
    rw [pow_zero,mul_one]
    congr 1
    ring
  let good (a : ℕ) :=
    signedNonresonance R (M^A) (1/(M:ℝ)^B) (θ a) ∧
      ∃ l : ℕ, 0 < l ∧ l ≤ M^Λ ∧
        (∀ i, near ((l:ℝ)*θ a) (R i) (1/(M:ℝ)^d)) ∧
        admissible (M^3) (1/(M:ℝ)^40) ((l:ℝ)*θ a)
  let T := T₀.filter good
  have out' : T₀.card < 2*T.card := out
  have st : T ⊆ T₀ := filter_subset _ _
  have tc : ⌈N*log (M:ℝ)⌉₊ < T.card := by
    have le : 2*⌈N*log (M:ℝ)⌉₊ ≤ ⌈(2*N+2)*log (M:ℝ)⌉₊ := by
      have u := Nat.ceil_lt_add_one (show 0 ≤ N*log (M:ℝ) by positivity)
      have v := Nat.le_ceil ((2*N+2)*log (M:ℝ))
      exact_mod_cast (show (2:ℝ)*⌈N*log (M:ℝ)⌉₊ ≤ ⌈(2*N+2)*log (M:ℝ)⌉₊ by nlinarith)
    omega
  have tgood (a : ↥T) := (mem_filter.mp a.property).2.2
  choose l lp len approx adm' using tgood
  let φ (a : ↥T) := (l a:ℝ)*θ a
  have topE : E j ≤ L := le_sup (f:=E) hj
  have lo : (M:ℝ) ≤ log H := by
    rw [faceHeightLog qpos Mpos]
    nlinarith only [ml,mul_nonneg (Nat.cast_nonneg (E j)) (show (0:ℝ) ≤ log M by linarith)]
  have lhi : log H ≤ M+(W+L)*(log M)^exponent := by
    have pe : 1 ≤ exponent := by
      unfold exponent
      linarith [div_nonneg (show (0:ℝ) ≤ 1 by norm_num) betaPos.le]
    have u : log (M:ℝ) ≤ (log (M:ℝ))^exponent := by
      simpa only [rpow_one] using rpow_le_rpow_of_exponent_le logM pe
    have v := mul_le_mul (Nat.cast_le.mpr topE) u (by linarith : 0 ≤ log (M:ℝ)) (Nat.cast_nonneg L)
    rw [faceHeightLog qpos Mpos]
    linarith only [mu,v]
  have HX : 1 ≤ H/(M:ℝ)^(s+1) := by
    have mpos : 1 ≤ (M:ℝ)^E j := one_le_pow₀ (by exact_mod_cast pM)
    have z := one_le_mul_of_one_le_of_one_le pX mpos
    dsimp [X,H,faceHeight] at z ⊢
    simpa only [pow_zero,mul_one,div_mul_eq_mul_div,div_mul_eq_mul_div] using z
  have ab (i : ℕ) (hi : i ∈ T₀) : (i:ℝ)*log p ≤ (W+L)*(log M)^exponent :=
    (abscissa i hi).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (Nat.cast_nonneg L)) (by positivity))
  refine ⟨m,j,T₀,T,hj,st,tc,ab,lo,lhi,φ,adm',?_⟩
  intro t n tn hn cover
  rcases cover with edge|ray
  · have multRoom : Λ + E j + 52 ≤ P := by dsimp [P]; omega
    apply edgeScaledTest (fun a : ↥T => θ a) l qpos pM multRoom len hn
    obtain ⟨D,Dc,good⟩ := edges t edge
    let embed (a : ↥T) : ↥T₀ := ⟨a.val,st a.property⟩
    have inj : Function.Injective embed := fun _ _ e => Subtype.ext (congrArg (fun a : ↥T₀ => a.val) e)
    let D' := D.preimage embed inj.injOn
    have c : D'.card ≤ 1 := by
      unfold D'
      rw [card_preimage]
      exact card_filter_le _ _ |>.trans Dc
    refine ⟨D',c,fun δ pd hd a ha => ?_⟩
    have no : embed a ∉ D := fun z => ha (mem_preimage.mpr z)
    have g := good n tn δ pd hd (embed a) no
    simpa only [θ,dite_eq_left (st a.property)] using g
  · obtain ⟨i,u,k,pu,um,eq,r⟩ := ray
    have small : b i ≤ M^47 := (bases i).trans (by
      have z := Nat.pow_le_pow_right Mpos (show 1 ≤ 47 by decide)
      simpa using z)
    refine ⟨∅,by simp,fun a _ => rayDivisorShift (k:=k) (pos i) Mpos small pu um
      (faceHeightPos qpos Mpos) HX hn ?_ (eq ▸ tn) ?_⟩
    · simpa only [eq,Nat.cast_mul,Nat.cast_pow] using r
    · rw [← rEq]
      exact approx a i

/-- Copy of `I4Contacto.Angles.effectiveFaceAngles` from `ArticleOne/I4ContactoAngleEffectiveFace.lean`. -/
theorem effectiveFaceAngles {S : Alphabet} {ι I : Type} [Fintype ι] {f : I → Series}
    (hs : PrimeSet S) (provider : RayMultiplierSupply)
    (base : ι → Expn S) (distinct : Function.Injective base)
    (pos : ∀ i, 1 < index S (base i)) (primitive : ∀ i, PrimitiveRay (base i))
    {p q U : ℕ} (hp : p.Prime) (hq : q.Prime) (ne : p ≠ q)
    {c loss : ℝ} (pc : 0 < c) (a : ∀ i, Effective.Data S (f i))
    (cover : FaceSupport base p q c loss U (Effective.support a))
    (J : ℕ) {N : ℝ} (pN : 0 ≤ N) :
    ∃ W > 0, ∀ᶠ M : ℕ in atTop, ∃ (H : ℕ) (T : Finset ℕ),
      M^2 < H ∧ H ≤ 4^M ∧ (M:ℝ)-1 ≤ log H ∧ log H ≤ M+W*(log M)^exponent ∧
      ⌈N*log M⌉₊ < T.card ∧ ∃ φ : ↥T → ℝ,
      (∀ a, admissible (M^3) (1/(M:ℝ)^40) (φ a)) ∧
      ∀ n ∈ multipleSet S H M J (Effective.support a),
        ∃ bad : Finset ↥T, bad.card ≤ 1 ∧ ∀ i ∉ bad, near (φ i) n (J/(M:ℝ)^52) := by
  let s := Fintype.card S+2
  obtain ⟨P,E,W,w,supply⟩ := StableI.Face.faceAngleSupplyWithAbscissae hs provider base distinct pos primitive
    ((Nat.coprime_primes hp hq).mpr ne) hp.one_lt hq.one_lt (s+1) J (loss:=loss) pN
  refine ⟨W,w,?_⟩
  have large := eventualSmallLogs exponent W (c*((s+1:ℕ):ℝ)) loss c pc
  filter_upwards [supply,roundedFaceWindow (B:=W) (r:=exponent),large,
    eventually_ge_atTop (2:ℕ),eventually_ge_atTop U] with M supply rounding large pm uM
  obtain ⟨m,j,T₀,T,hj,sub,count,abscissa,h₁,h₂,φ,adm,test⟩ := supply
  let H := faceHeight q m M P (E j)
  have pH : 0 < H := faceHeightPos hq.pos (by omega)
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
  rcases cover t supp with cofactor|dominant|ray
  · exact Or.inl (cofactorEdge hp hq tp (by omega) T₀ cut' cofactor)
  · refine Or.inl (dominantEdge hp tp T₀ abscissa ?_)
    have d := log_le_log (show (0:ℝ) < H/(M:ℝ)^(s+1) by positivity) cut'
    rw [log_div pH.ne' (by positivity),log_pow] at d
    have z := mul_le_mul_of_nonneg_left (show (M:ℝ)-((s+1:ℕ):ℝ)*log M ≤ log t by linarith) pc.le
    linarith only [z,large,dominant]
  · obtain ⟨i,u,k,pu,le,eq⟩ := ray
    exact Or.inr ⟨i,u,k,pu,le.trans uM,eq,cut'⟩

set_option maxHeartbeats 900000 in
/-- Copy of `I4Contacto.Angles.faceAvailableOfScore` from `ArticleOne/I4ContactoAngleFaceAvailable.lean`. -/
theorem faceAvailableOfScore {S : Alphabet} {ι I : Type} [Fintype ι] {f : I → Series}
    (hs : PrimeSet S) (sol : ∀ i, SolutionOn S (f i)) (provider : RayMultiplierSupply)
    (base : ι → Expn S) (distinct : Function.Injective base)
    (pos : ∀ i, 1 < index S (base i)) (primitive : ∀ i, PrimitiveRay (base i))
    {p q U : ℕ} (hp : p.Prime) (hq : q.Prime) (ne : p ≠ q)
    {c loss : ℝ} (pc : 0 < c) (a : ∀ i, Effective.Data S (f i))
    (cover : FaceSupport base p q c loss U (Effective.support a))
    (d J M₀ : ℕ) (score : ScoreSamplingPrinciple d) :
    ∃ (B : ℝ) (start : ℕ), 0 ≤ B ∧ ∀ m : ℕ, start ≤ m →
      ∃ H, Effective.Available51 hs a d J M₀ (1/16) H ∧ 0 < H ∧
        (m:ℝ) ≤ log H ∧ log H ≤ m+B*(log m)^exponent := by
  let N := 2*(10^10:ℝ)*(d:ℝ)^2
  let K := N+1
  have pN : 0 ≤ N := by unfold N; positivity
  have pK : 0 ≤ K := by unfold K; positivity
  obtain ⟨W,w,h⟩ := StableI.Face.effectiveFaceAngles hs provider base distinct pos primitive hp hq ne pc a cover J pN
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

/-- Copy of `I4Contacto.Angles.faceLocalHouseOfScore` from `ArticleOne/I4ContactoAngleFaceLocalCore.lean`. -/
theorem faceLocalHouseOfScore {F : Type*} [NormedField F] [CompleteSpace F]
    {I ι : Type} [Fintype I] [Fintype ι] {S : Alphabet} {f : I → Series} {α : K}
    (hs : PrimeSet S) (sol : ∀ i, SolutionOn S (f i))
    (li : LinearIndependent K (cl ∘ f)) (φ : K →+* F) (nz : α ≠ 0) (lt : ‖φ α‖ < 1)
    (provider : RayMultiplierSupply)
    (base : ι → Expn S) (distinct : Function.Injective base)
    (pos : ∀ i, 1 < index S (base i)) (primitive : ∀ i, PrimitiveRay (base i))
    {p q U : ℕ} (hp : p.Prime) (hq : q.Prime) (ne : p ≠ q)
    {c loss : ℝ} (pc : 0 < c) (a : ∀ i, Effective.Data S (f i))
    (cover : FaceSupport base p q c loss U (Effective.support a))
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
  obtain ⟨B,start,pB,w⟩ := StableI.Face.faceAvailableOfScore hs sol provider base distinct pos primitive hp hq ne pc a cover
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

/-- Copy of `I4Contacto.Angles.faceLocalHouse` from `ArticleOne/I4ContactoAngleFaceLocal.lean`. -/
theorem faceLocalHouse {F : Type*} [NormedField F] [CompleteSpace F]
    {I ι : Type} [Fintype I] [Fintype ι] {S : Alphabet} {f : I → Series} {α : K}
    (hs : PrimeSet S) (sol : ∀ i, SolutionOn S (f i))
    (li : LinearIndependent K (cl ∘ f)) (φ : K →+* F) (nz : α ≠ 0) (lt : ‖φ α‖ < 1)
    (provider : RayMultiplierSupply)
    (base : ι → Expn S) (pos : ∀ i, 1 < index S (base i))
    {p q U : ℕ} (hp : p.Prime) (hq : q.Prime) (ne : p ≠ q)
    {c loss : ℝ} (pc : 0 < c) (a : ∀ i, Effective.Data S (f i))
    (cover : FaceSupport base p q c loss U (Effective.support a)) :
    ∃ s : Constants, ∀ (L : IntermediateField ℚ K) [NumberField L], (s : Set K) ⊆ L →
    ∀ η : ℝ, η = 0 ∨ η = 1 → Extension φ L η → ∀ u : ℕ,
    ∃ C₁ C₂ h₀ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∀ (P : MvPolynomial I K) (h : ℝ),
      P ≠ 0 → P.totalDegree ≤ u → h₀ ≤ h → IntegralHouse L P (exp h) →
      exp (-(C₁*h*exp (C₂*(log (log h))^exponent))) ≤
        ‖eval₂Hom φ (values51 φ α f) P‖ := by
  obtain ⟨B,pB,primitive,support⟩ := normalizeFaceSupport hs base pos cover
  exact StableI.Face.faceLocalHouseOfScore hs sol li φ nz lt provider (fun i : ↥B => i.val)
    Subtype.val_injective (fun i => pB i i.property) (fun i => primitive i i.property)
    hp hq ne pc a support (fun _ d => scoreSamplingPrinciple d)

end
end StableI.Face
