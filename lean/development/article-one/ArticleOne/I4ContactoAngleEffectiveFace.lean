import ArticleOne.I4ContactoAngleFaceCofactor
import ArticleOne.I4ContactoAngleIntegerScale
import ArticleOne.I4ContactoEffective
open ArticleI ArticleI.Manuscript Real Filter Finset
open scoped Classical
namespace I4Contacto.Angles
noncomputable section

def FaceSupport {S : Alphabet} {ι : Type} (base : ι → Expn S) (p q : ℕ)
    (c loss : ℝ) (U : ℕ) (allow : ℕ → Prop) : Prop :=
  ∀ t : ℕ, allow t →
    (t:ℝ) ≤ (p:ℝ)^t.factorization p*(q:ℝ)^t.factorization q*exp loss ∨
      c*log t-loss ≤ (t.factorization p:ℝ)*log p ∨
      ∃ (i : ι) (u k : ℕ), 0 < u ∧ u ≤ U ∧ t = u*index S (base i)^k

theorem effectiveFaceAngles {S : Alphabet} {ι I : Type} [Fintype ι] {f : I → Series}
    (hs : PrimeSet S) (arith : RationalPadicSubspaceTheorem)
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
  obtain ⟨P,E,W,w,supply⟩ := faceAngleSupplyWithAbscissae hs arith base distinct pos primitive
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
