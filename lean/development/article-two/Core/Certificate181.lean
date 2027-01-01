import Core.Format181
import Core.Bridge181
import Core.Values181
import Core.Jets181
noncomputable section
namespace II181
open II105 II106 II107 II108 Finset Filter
open scoped Classical NumberField
variable {K Ω : Type} [Field K] [CharZero K] [NormedField Ω] [Algebra K Ω] {l q : ℕ} [Fact l.Prime]
    {I : Type} {G : I → Type} {t : Data l q I G} {N : I → Set (K × K)}
    {α : K} {H : ℕ}
variable [CompleteSpace Ω] (s : Finset (Good t N α H))
theorem seriesVal (F : ∀ b : Block N, G b.1 → Germ K) (hq : 2 ≤ q)
    (sol : ∀ b g, solves t b.1 b.2.val g (F b g)) (hz : ‖algebraMap K Ω α‖ < 1)
    (k : ℕ) (u : Used s) :
    atVal ((algebraMap K Ω α ^ q^H) ^ q^k) (series F u.val.val)
      (II181.valAt N Ω α F (H+k) u.val.val) := by
  unfold series
  apply atVal.expandAt
  have le : 0 < lab u.val.val := u.val.val.property.1
  constructor
  · apply II181.converges t _ _ _ _ (sol _ _) hq
    simp only [norm_pow]
    exact pow_lt_one₀ (by positivity)
      (pow_lt_one₀ (by positivity) (pow_lt_one₀ (norm_nonneg _) hz (by positivity)) (by positivity)) le.ne'
  · simp only [II181.ev,II181.term,plain,II181.valAt,lab,pow_add,pow_mul]

variable {p : ℕ} [Fact p.Prime] [NormedAlgebra ℚ_[p] Ω] [IsUltrametricDist Ω]
variable (F : ∀ b : Block N, G b.1 → Germ K)
variable (act : active t N) (hq : 2 ≤ q) (hl : Nat.Coprime q l)
include p in
theorem certify (sol : ∀ b g, solves t b.1 b.2.val g (F b g))
    (ha : 0 < ‖algebraMap K Ω α‖) (hz : ‖algebraMap K Ω α‖ < 1)
    (hc : contactFixed s F)
    (P : MvPolynomial (Fin ((tower s act hq hl).size 0)) K) (hn : P ≠ 0)
    (hd : fieldData s F act hq hl P) :
    certified (tower s act hq hl) (fun k u => II181.valAt N Ω α F k u.val) H q P := by
  obtain ⟨E,fe,ne,ι,a,he,Y,b,c,hb,hY,A,hA,clear⟩ := hd
  let Z := fun u : Used s =>
    PowerSeries.expand (label s u) u.val.val.property.1.ne' (Y (liftUsed s act u))
  have agree (u : Used s) : PowerSeries.map ι (Z u) = series F u.val.val := by
    ext n
    simp only [Z,series,PowerSeries.coeff_map,PowerSeries.coeff_expand,label]
    split
    · rw [← PowerSeries.coeff_map,(hY _).1]; rfl
    · exact map_zero _
  have ct : UniformContact (label s) Z := by
    apply descend ι
    rw [show PowerSeries.map ι ∘ Z = _ from funext agree]
    exact restrictContact s F act hc
  have ctr (u : Used s) : controlled b c (Z u) := (hY _).2.expandBy _ _
  let σ := (algebraMap K Ω).comp ι
  have baseEq : σ (a ^ (q^H)) = (algebraMap K Ω α) ^ (q^H) := by simp [σ,he]
  obtain ⟨pol,hp⟩ := sizePoly s act hq hl
  refine ⟨E,fe,ne,ι,a^(q^H),fun k => Z ∘ listed s k,A,hA,?_,?_,⟨pol,Eventually.of_forall hp⟩,
    Eventually.of_forall ?_,contactTower s act hq hl Z ct,
    coefficients _ hb (fun k i => ctr (listed s k i)),Eventually.of_forall ?_,?_⟩
  · rw [baseEq,norm_pow]; exact pow_pos ha _
  · rw [baseEq,norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hz (by positivity)
  · intro k i z h
    exact II180.converges (p:=p) σ z h (Z (listed s k i)) b hb ((c:ℝ)+1) (by positivity)
      (fun n => (ctr (listed s k i) n n le_rfl).2)
  · intro k
    funext i
    have ev := (II181.seriesVal s F hq sol hz k (listed s k i)).2
    rw [← agree,← baseEq] at ev
    simp only [II181.ev,term,PowerSeries.coeff_map] at ev
    exact ev.symm
  · filter_upwards [clear] with k hk
    obtain ⟨d,hne,hx⟩ := hk
    have pn := mt (tower_degree (tower s act hq hl) P k).2.mp hn
    obtain ⟨W,wn,de,hs,eq⟩ := clean ι _ pn _ d hne hx
    exact ⟨W,wn,de,hs,d,eq⟩
end II181
