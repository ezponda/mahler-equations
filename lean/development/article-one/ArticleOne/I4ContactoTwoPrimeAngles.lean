import ArticleOne.I4ContactoAngleIntegerScale
import ArticleOne.I4ContactoAngleFaceCofactor

open ArticleI Real Filter Finset
open scoped Classical
namespace I4Contacto.Angles
noncomputable section

/-- Bounded cofactor or dominant distinguished prime, the two alternatives of §6.4. -/
def TwoPrimeSupport (p q : ℕ) (c loss : ℝ) (allow : ℕ → Prop) : Prop :=
  ∀ t : ℕ, allow t →
    (t:ℝ) ≤ (p:ℝ)^t.factorization p*(q:ℝ)^t.factorization q*exp loss ∨
      c*log t-loss ≤ (t.factorization p:ℝ)*log p

/-- The actual integer scales of §6.4. The atlas angles are used with multiplier one. -/
theorem effectiveTwoPrimeAngles {S : Alphabet} {allow : ℕ → Prop}
    {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (ne : p ≠ q)
    {c loss : ℝ} (pc : 0 < c) (cover : TwoPrimeSupport p q c loss allow)
    (J : ℕ) {N : ℝ} (pN : 0 ≤ N) :
    ∃ W > 0, ∀ᶠ M : ℕ in atTop, ∃ (H : ℕ) (T : Finset ℕ),
      M^2 < H ∧ H ≤ 4^M ∧ (M:ℝ)-1 ≤ log H ∧ log H ≤ M+W*(log M)^exponent ∧
      ⌈N*log M⌉₊ < T.card ∧ ∃ θ : ↥T → ℝ,
      (∀ a, admissible (M^3) (1/(M:ℝ)^40) (θ a)) ∧
      ∀ n ∈ multipleSet S H M J allow,
        ∃ bad : Finset ↥T, bad.card ≤ 1 ∧ ∀ i ∉ bad, near (θ i) n (J/(M:ℝ)^52) := by
  let s := Fintype.card S+3
  let P : ℕ := 100
  let κ : ℝ := ((P+s:ℕ):ℝ)+1
  have pκ : 0 < κ := by unfold κ; positivity
  obtain ⟨W,w,initial⟩ := angleSupplyWithAbscissae ((Nat.coprime_primes hp hq).mpr ne)
    hp.one_lt hq.one_lt (L₀:=((P+s:ℕ):ℝ)) (L₁:=loss)
    pκ pN (le_refl (1:ℝ)) (Nat.cast_nonneg P) (by unfold κ; linarith [Nat.cast_nonneg (α:=ℝ) (P+s)])
  have geom := (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually initial
  have large := eventualSmallLogs exponent W (c*(s:ℝ)) loss c pc
  refine ⟨W,w,?_⟩
  filter_upwards [geom,roundedFaceWindow (B:=W) (r:=exponent),large,eventually_ge_atTop (2:ℕ)]
    with M geom rounding large pm
  have pM : 0 < M := by omega
  obtain ⟨m,ml,mu,T,many,abscissa,θ,adm,test⟩ := geom
  let H := faceHeight q m M P 0
  have pH : 0 < H := faceHeightPos hq.pos pM
  have low : (M:ℝ) ≤ log H := by rw [faceHeightLog hq.pos pM]; push_cast; linarith
  have high : log H ≤ M+W*(log M)^exponent := by
    rw [faceHeightLog hq.pos pM]; push_cast; linarith
  obtain ⟨Htwo,hlo,hhi,l,u⟩ := rounding pH low high
  refine ⟨⌊H⌋₊,T,hlo,hhi,l,u,many,θ,fun i => ?_,?_⟩
  · have a := initialNat (C:=1) (θ:=θ i) pM (by simpa only [Nat.cast_one] using adm i)
    simpa only [one_mul,mul_one] using a
  rintro n ⟨_,hn,t,_,supp,cut,dv⟩
  have cut' : H/(M:ℝ)^s ≤ t := by
    have z := floorSupport Htwo pm cut
    simpa only [s,add_assoc] using z
  have tp : 0 < t := by exact_mod_cast (show (0:ℝ) < t from (by positivity : 0 < H/(M:ℝ)^s).trans_le cut')
  have hn' : (n:ℝ) ≤ J*H :=
    (show (n:ℝ) ≤ J*(⌊H⌋₊:ℝ) by exact_mod_cast hn).trans
      (mul_le_mul_of_nonneg_left (Nat.floor_le pH.le) (Nat.cast_nonneg J))
  have edge : edgeDivisor p q m T (((P+s:ℕ):ℝ)*log M+loss) t := by
    rcases cover t supp with cofactor|dominant
    · exact cofactorEdge hp hq tp (by omega) T cut' cofactor
    · refine dominantEdge hp tp T abscissa ?_
      have d := log_le_log (show (0:ℝ) < H/(M:ℝ)^s by positivity) cut'
      rw [log_div pH.ne' (by positivity),log_pow] at d
      have z := mul_le_mul_of_nonneg_left (show (M:ℝ)-(s:ℝ)*log M ≤ log t by linarith) pc.le
      linarith only [z,large,dominant]
  obtain ⟨bad,card,near⟩ := test t edge
  let δ : ℝ := J/(M:ℝ)^52
  have hM : (0:ℝ) < M := Nat.cast_pos.mpr pM
  have expBound : (M:ℝ)^52 ≤ (M:ℝ)^P :=
    pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ M by omega)) (by decide)
  have size : (n:ℝ) ≤ δ*(q:ℝ)^m := by
    apply hn'.trans
    unfold δ H faceHeight
    rw [pow_zero,mul_one,← mul_div_assoc,div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_left (by positivity) (pow_pos hM _) expBound
  exact ⟨bad,card,fun i hi => near n dv δ (by unfold δ; positivity) size i hi⟩

end
end I4Contacto.Angles
