import ArticleOne.I4ContactoAngleFaceScale
import ArticleOne.I4ContactoAngleR4Rays
import Mathlib.Data.Finset.Preimage
open ArticleI ArticleI.Manuscript Real Finset Filter
open scoped Classical
namespace I4Contacto.Angles
noncomputable section

theorem faceAngleSupplyWithAbscissae {S : Alphabet} {ι : Type} [Fintype ι]
    (hs : PrimeSet S) (arith : RationalPadicSubspaceTheorem)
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
    r4RayMultipliers (α:=ℕ) hs arith base distinct pos primitive (d:=d) (by omega)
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

theorem faceAngleSupply {S : Alphabet} {ι : Type} [Fintype ι]
    (hs : PrimeSet S) (arith : RationalPadicSubspaceTheorem)
    (base : ι → Expn S) (distinct : Function.Injective base)
    (pos : ∀ i, 1 < index S (base i)) (primitive : ∀ i, PrimitiveRay (base i))
    {p q : ℕ} (cop : p.Coprime q) (hp : 1 < p) (hq : 1 < q)
    (s J : ℕ) {N loss : ℝ} (pN : 0 ≤ N) :
    ∃ (P : ℕ) (E : ℕ → ℕ) (W : ℝ), 0 < W ∧ ∀ᶠ M : ℕ in atTop,
      ∃ (m j : ℕ) (T₀ T : Finset ℕ), j ∈ rayScales ι ∧ T ⊆ T₀ ∧ ⌈N*log M⌉₊ < T.card ∧
        let H := faceHeight q m M P (E j)
        (M:ℝ) ≤ log H ∧ log H ≤ M+W*(log M)^exponent ∧
        ∃ φ : ↥T → ℝ, (∀ a, admissible (M^3) (1/(M:ℝ)^40) (φ a)) ∧
          ∀ t n : ℕ, t ∣ n → (n:ℝ) ≤ J*H →
            (edgeDivisor p q m T₀ (((P+s:ℕ):ℝ)*log M+loss) t ∨
              ∃ (i : ι) (u k : ℕ), 0 < u ∧ u ≤ M ∧ t = u*index S (base i)^k ∧
                H/(M:ℝ)^s ≤ (t:ℝ)) →
            ∃ bad : Finset ↥T, bad.card ≤ 1 ∧ ∀ a ∉ bad, near (φ a) n (J/(M:ℝ)^52) := by
  obtain ⟨P,E,W,pW,h⟩ := faceAngleSupplyWithAbscissae hs arith base distinct pos primitive cop hp hq s J pN
  refine ⟨P,E,W,pW,?_⟩
  filter_upwards [h] with M hM
  obtain ⟨m,j,T₀,T,hj,st,tc,_,lo,hi,φ,adm,rest⟩ := hM
  exact ⟨m,j,T₀,T,hj,st,tc,lo,hi,φ,adm,rest⟩
