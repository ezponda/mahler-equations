import Core.Bounds
import Core.Clear
import Core.Active
noncomputable section
namespace II108
open II105 II106 II107 Filter
open scoped NumberField Classical
variable {K : Type} [Field K] [CharZero K] {l q : ℕ} [Fact l.Prime]
    {I : Type} {G : I → Type} {t : Data l q I G} {N : I → Set (K × K)}
    {α : K} {H : ℕ}
variable (s : Finset (Good t N α H)) (F : ∀ b : Block N, G b.1 → Germ K)
def rectangle (u : Index q G N) :=
  ∃ z ∈ s, tag u = tag z.val ∧ (jet u).1 ≤ (jet z.val).1 ∧
    (jet u).2.1 ≤ (jet z.val).2.1 ∧ (jet u).2.2 ≤ (jet z.val).2.2
abbrev Zone := {u // rectangle s u}
def liftUsed (act : active t N) : Used s ↪ Zone s where
  toFun u := ⟨u.val.val,by
    obtain ⟨k,hk⟩ := u.property
    obtain ⟨z,hz,ht,hj,hr,hs,_⟩ := reach s act k u.val hk
    exact ⟨z,hz,ht,hj,hr,hs⟩⟩
  inj' := fun _ _ he => Subtype.ext (Subtype.ext (congrArg (fun u : Zone s => u.val) he))
def contactFixed :=
  UniformContact (fun u : Zone s => lab u.val) (fun u => series F u.val)
theorem restrictContact (act : active t N) (hc : contactFixed s F) :
    UniformContact (label s) (fun u => series F u.val.val) := by
  obtain ⟨B,h⟩ := hc
  exact ⟨B,fun m D L i => h m D L (i.trans (liftUsed s act))⟩

variable (act : active t N) (hq : 2 ≤ q) (hl : Nat.Coprime q l)
def fieldData (P : MvPolynomial (Fin ((tower s act hq hl).size 0)) K) :=
  ∃ (E : Type) (_ : Field E) (_ : NumberField E) (ι : E →+* K) (a : E),
    ι a = α ∧ ∃ (Y : Zone s → PowerSeries E) (b c : ℕ), 1 ≤ b ∧
      (∀ u, PowerSeries.map ι (Y u) = plain F u.val ∧ controlled b c (Y u)) ∧
      ∃ A : ℝ, 0 < A ∧ ∀ᶠ k in atTop, ∃ d : K, d ≠ 0 ∧
        ∀ m, ∃ x : 𝓞 E, ι (x:E) = d * ((tower s act hq hl).push P k).coeff m ∧
          ∀ τ : E →+* ℂ, ‖τ (x:E)‖ ≤ Real.exp (Real.exp (A*k))

variable [Algebra K ℂ]
theorem certify (sol : ∀ b g, solves t b.1 b.2.val g (F b g))
    (ha : 0 < ‖algebraMap K ℂ α‖) (hz : ‖algebraMap K ℂ α‖ < 1)
    (hc : contactFixed s F)
    (P : MvPolynomial (Fin ((tower s act hq hl).size 0)) K) (hn : P ≠ 0)
    (hd : fieldData s F act hq hl P) :
    certified (tower s act hq hl) (fun k u => valAt N α F k u.val) H q P := by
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
  let σ := (algebraMap K ℂ).comp ι
  have baseEq : σ (a ^ (q^H)) = (algebraMap K ℂ α) ^ (q^H) := by simp [σ,he]
  obtain ⟨p,hp⟩ := sizePoly s act hq hl
  refine ⟨E,fe,ne,ι,a^(q^H),fun k => Z ∘ listed s k,A,hA,?_,?_,⟨p,Eventually.of_forall hp⟩,
    Eventually.of_forall ?_,contactTower s act hq hl Z ct,
    coefficients _ hb (fun k i => ctr (listed s k i)),Eventually.of_forall ?_,?_⟩
  · rw [baseEq,norm_pow]; exact pow_pos ha _
  · rw [baseEq,norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hz (by positivity)
  · intro k i z h
    exact (ctr _).sums z h σ
  · intro k
    funext i
    have ev := (seriesVal s F hq sol hz k (listed s k i)).2
    rw [← agree,← baseEq] at ev
    simp only [II107.ev,term,PowerSeries.coeff_map] at ev
    exact ev.symm
  · filter_upwards [clear] with k hk
    obtain ⟨d,hne,hx⟩ := hk
    have pn := mt (tower_degree (tower s act hq hl) P k).2.mp hn
    obtain ⟨W,wn,de,hs,eq⟩ := clean ι _ pn _ d hne hx
    exact ⟨W,wn,de,hs,d,eq⟩
