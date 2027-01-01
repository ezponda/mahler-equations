import Exact.DropPrime

/-! Selection of the coefficients at multiples of a prime power.
The alphabet restriction applies only to the operator. -/
noncomputable section
namespace ArticleI
open PowerSeries
variable {p d : ℕ} {S : Alphabet}

def down (d : ℕ) : Module.End K Series where
  toFun f := mk fun n => coeff (d*n) f
  map_add' f g := by ext; simp
  map_smul' c f := by ext; simp

theorem downCoeff (d n : ℕ) (f : Series) : coeff n (down d f) = coeff (d*n) f :=
  by simp [down]

theorem cancelDown (hd : 0 < d) (f : Series) : down d (V d f) = f := by
  ext n
  simp [downCoeff,V,Nat.mul_div_cancel_left _ hd]

theorem coprimeDown (h : Nat.Coprime d p) (f : Series) :
    down p (V d f) = V d (down p f) := by
  ext n
  rw [downCoeff,V,V,coeff_mk,coeff_mk,downCoeff]
  by_cases e : d ∣ n
  · rw [if_pos (dvd_mul_of_dvd_right e p),if_pos e,Nat.mul_div_assoc _ e]
  · rw [if_neg (mt h.dvd_of_dvd_mul_left e),if_neg e]

theorem downSeed (hp : p.Prime) {f : Series} (h : f ∈ seedSpace) :
    down p f ∈ seedSpace := by
  induction h using Submodule.span_induction with
  | mem f h =>
    obtain ⟨d,hd,i,rfl⟩ := h
    by_cases e : p ∣ d
    · obtain ⟨m,rfl⟩ := e
      have hm := Nat.pos_of_mul_pos_left hd
      rw [← Vcompose hp.pos.ne' hm.ne',cancelDown hp.pos]
      exact dilateMem hm (seedMem i)
    rw [coprimeDown (hp.coprime_iff_not_dvd.mpr e).symm]
    apply dilateMem hd
    have eq : down p (seed (seedSequence i)) = seedSequence i p • seed (seedSequence i) := by
      ext n
      by_cases hn : n = 0 <;> simp [downCoeff,seed,hn,hp.ne_zero]
    rw [eq]
    exact seedSpace.smul_mem _ (seedMem i)
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact seedSpace.add_mem hx hy
  | smul a x _ hx => rw [map_smul]; exact seedSpace.smul_mem a hx

theorem downPower (hp : p.Prime) {f : Series} (h : f ∈ seedSpace) (n : ℕ) :
    down (p^n) f ∈ seedSpace := by
  induction n with
  | zero => rwa [pow_zero,show down 1 f = f by ext; simp [downCoeff]]
  | succ n ih =>
    rw [show down (p^(n+1)) f = down p (down (p^n) f) by
      ext; simp [downCoeff,pow_succ,mul_assoc]]
    exact downSeed hp ih

theorem outsideCoprime (hs : PrimeSet S) (hp : p.Prime) (absent : p ∉ S)
    (a : S →₀ ℕ) : Nat.Coprime p (index S a) := by
  apply hp.coprime_iff_not_dvd.mpr
  intro h
  obtain ⟨j,_,e⟩ := (hp.prime.dvd_finsetProd_iff _).mp h
  have eq := (Nat.prime_dvd_prime_iff_eq hp (hs _ j.property)).mp (hp.dvd_of_dvd_pow e)
  exact absent (eq.symm ▸ j.property)

theorem downOperator (hs : PrimeSet S) (hp : p.Prime) (absent : p ∉ S)
    (P : MvPolynomial S K) (f : Series) (n : ℕ) :
    down (p^n) (applyOp S P f) = applyOp S P (down (p^n) f) := by
  simp only [applyOp,map_sum,map_smul]
  exact Finset.sum_congr rfl fun a _ => by
    rw [coprimeDown ((outsideCoprime hs hp absent a).pow_left n).symm]
end ArticleI
