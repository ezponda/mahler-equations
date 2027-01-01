import ArticleOne.I4ContactoAngleEffectiveFace
import ArticleOne.I4ContactoAngleScoreMeasured
import Mathlib.Data.Finset.Preimage
open ArticleI ArticleI.Manuscript Real Filter Finset
open scoped Classical
namespace I4Contacto.Angles
noncomputable section

def scoreCount (M d : ℕ) : ℕ :=
  ⌈(10^10:ℝ)*(d:ℝ)^2*log ((M:ℝ)^2)⌉₊

def ScoreSamplingPrinciple (d : ℕ) : Prop :=
  ∀ᶠ M : ℕ in atTop, ∀ (T : Finset ℕ) (θ : ↥T → ℝ), T.card = scoreCount M d →
    (∀ i, admissible (M^3) (1/(M:ℝ)^40) (θ i)) → ScoreSamplingTails M d θ

theorem restrictAngleTests {T T' : Finset ℕ} (ht : T' ⊆ T) (θ : ↥T → ℝ) {a : ℕ} {δ : ℝ}
    (test : ∃ E : Finset ↥T, E.card ≤ 1 ∧ ∀ i ∉ E, near (θ i) a δ) :
    ∃ E : Finset ↥T', E.card ≤ 1 ∧
      ∀ i ∉ E, near (θ ⟨i.val,ht i.property⟩) a δ := by
  obtain ⟨E,e,z⟩ := test
  let f (i : ↥T') : ↥T := ⟨i.val,ht i.property⟩
  have inj : Function.Injective f := fun _ _ h => Subtype.ext (congrArg (fun i : ↥T => i.val) h)
  refine ⟨E.preimage f inj.injOn,?_,fun i hi => z (f i) (fun k => hi (mem_preimage.mpr k))⟩
  rw [card_preimage]
  exact (card_filter_le _ _).trans e

set_option maxHeartbeats 900000 in
theorem faceAvailableOfScore {S : Alphabet} {ι I : Type} [Fintype ι] {f : I → Series}
    (hs : PrimeSet S) (sol : ∀ i, SolutionOn S (f i)) (arith : RationalPadicSubspaceTheorem)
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
  obtain ⟨W,w,h⟩ := effectiveFaceAngles hs arith base distinct pos primitive hp hq ne pc a cover J pN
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
