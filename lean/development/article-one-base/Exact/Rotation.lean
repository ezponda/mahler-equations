import Exact.Roots
import Exact.FunctionalRank

/-! Rotations of actual power series, modulo the classes fixed up to
rational terms. This ambient quotient is larger than the paper's Q_T / I_p. -/
noncomputable section
namespace ArticleI
open PowerSeries
variable {p : ℕ}

def rotate (g : Rot p) : Module.End K Series where
  toFun := rescale (rootVal p g)
  map_add' := map_add _
  map_smul' := by
    intro a f
    apply PowerSeries.ext
    intro i
    simp [coeff_rescale,mul_left_comm]

theorem rotateOne (f : Series) : rotate (1 : Rot p) f = f := by
  change rescale (rootVal p 1) f = _
  rw [map_one,rescale_one]
  rfl

theorem rotateMul (g h : Rot p) (f : Series) : rotate (g*h) f = rotate g (rotate h f) := by
  change rescale (rootVal p (g*h)) f = rescale _ (rescale _ f)
  rw [rescale_rescale,map_mul,mul_comm]

theorem rotatePolynomial (g : Rot p) (N : Polynomial K) :
    rotate g (N : Series) = (N.comp (Polynomial.C (rootVal p g)*Polynomial.X) : Series) := by
  let a := rootVal p g
  have c (b : K) : rescale a (C b) = C b := by
    apply PowerSeries.ext
    intro n
    by_cases h : n = 0 <;> simp [coeff_rescale,coeff_C,h]
  change rescale a (N : Series) = _
  induction N using Polynomial.induction_on' with
  | add f k h e => rw [Polynomial.coe_add,map_add,h,e,Polynomial.add_comp,Polynomial.coe_add]
  | monomial n b =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial,Polynomial.mul_comp,Polynomial.C_comp,
      Polynomial.pow_comp,Polynomial.X_comp,Polynomial.coe_mul,Polynomial.coe_C,
      Polynomial.coe_pow,Polynomial.coe_X,map_mul,map_pow,c,rescale_X,
      Polynomial.coe_mul,Polynomial.coe_C,Polynomial.coe_pow,Polynomial.coe_mul,
      Polynomial.coe_C,Polynomial.coe_X]

theorem rotateRational (g : Rot p) {f : Series} (h : f ∈ rational) :
    rotate g f ∈ rational := by
  obtain ⟨N,D,h0,eq⟩ := h
  let X := Polynomial.C (rootVal p g)*Polynomial.X
  refine ⟨N.comp X,D.comp X,by simpa [X,Polynomial.eval_comp] using h0,?_⟩
  unfold X
  rw [← rotatePolynomial,← rotatePolynomial,← eq]
  exact (map_mul (rescale (rootVal p g)) _ _).symm

theorem rotateDilate (g : Rot p) {d : ℕ} (hd : 0 < d) (f : Series) :
    rotate g (V d f) = V d (rotate (g^d) f) := by
  apply PowerSeries.ext
  intro n
  change coeff n (rescale (rootVal p g) (V d f)) =
    coeff n (V d (rescale (rootVal p (g^d)) f))
  by_cases hn : d ∣ n
  · obtain ⟨j,rfl⟩ := hn
    simp [V,coeff_rescale,Nat.mul_div_cancel_left _ hd,pow_mul]
  · simp [V,coeff_rescale,hn]

def fixedMod (p : ℕ) : Submodule K Series where
  carrier := {f | ∀ g : Rot p, rotate g f - f ∈ rational}
  zero_mem' := by simp
  add_mem' := by
    intro f h a b g
    rw [map_add,add_sub_add_comm]
    exact rational.add_mem (a g) (b g)
  smul_mem' := by
    intro c f a g
    rw [map_smul,← smul_sub]
    exact rational.smul_mem c (a g)

theorem rationalFixed (p : ℕ) : rational ≤ fixedMod p :=
  fun _ h g => rational.sub_mem (rotateRational g h) h

abbrev Moving (p : ℕ) := Series ⧸ fixedMod p
def mobile (p : ℕ) := (fixedMod p).mkQ

theorem rotateFixed (g : Rot p) :
    fixedMod p ≤ (fixedMod p).comap (rotate g) := by
  intro f h t
  rw [← rotateMul,mul_comm,rotateMul,← map_sub]
  exact rotateRational g (h t)

def rotations (p : ℕ) : Rot p →* Module.End K (Moving p) where
  toFun g := (fixedMod p).mapQ (fixedMod p) (rotate g) (rotateFixed g)
  map_one' := by
    apply LinearMap.ext
    intro x
    obtain ⟨f,rfl⟩ := (fixedMod p).mkQ_surjective x
    simp only [Submodule.mkQ_apply,Submodule.mapQ_apply,rotateOne,Module.End.one_apply]
  map_mul' := by
    intro g t
    apply LinearMap.ext
    intro x
    obtain ⟨f,rfl⟩ := (fixedMod p).mkQ_surjective x
    simp only [Submodule.mkQ_apply,Submodule.mapQ_apply,rotateMul,Module.End.mul_apply]

theorem rotationValue (g : Rot p) (f : Series) :
    rotations p g (mobile p f) = mobile p (rotate g f) := rfl

theorem dilationFixed {d : ℕ} (hd : 0 < d) :
    fixedMod p ≤ (fixedMod p).comap (expand d hd.ne').toLinearMap := by
  intro f h g
  change rotate g (expand d hd.ne' f) - expand d hd.ne' f ∈ rational
  rw [← Vexpand,rotateDilate g hd, Vexpand hd.ne',Vexpand hd.ne',← map_sub,← Vexpand]
  obtain ⟨N,D,k⟩ := h (g^d)
  exact ⟨_,_,composeRep k hd⟩

def dilateMoving (p : ℕ) (d : ℕ) (hd : 0 < d) : Module.End K (Moving p) :=
  (fixedMod p).mapQ (fixedMod p) (expand d hd.ne').toLinearMap (dilationFixed hd)

theorem rotateMoving (g : Rot p) {d : ℕ} (hd : 0 < d) (f : Series) :
    rotations p g (mobile p (V d f)) = dilateMoving p d hd (rotations p (g^d) (mobile p f)) := by
  rw [rotationValue,rotateDilate g hd,Vexpand hd.ne']
  rfl

theorem mobileFixedZero (hp : p.Prime) {v : Moving p}
    (h : ∀ g, rotations p g v = v) : v = 0 := by
  obtain ⟨f,rfl⟩ := (fixedMod p).mkQ_surjective v
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  intro g
  have diff : rotate g f-f ∈ fixedMod p := (Submodule.Quotient.eq _).mp (h g)
  let a := cl (rotate g f-f)
  have e (i : ℕ) : cl (rotate (g^i) f-f) = (i:K) • a := by
    induction i with
    | zero => simp [rotateOne]
    | succ i ih =>
      have t := (Submodule.Quotient.eq rational).mpr (diff (g^i))
      change cl (rotate (g^i) (rotate g f-f)) = a at t
      rw [pow_succ,rotateMul,← sub_add_sub_cancel _ (rotate (g^i) f) f,← map_sub (rotate _),
        map_add,t,ih,Nat.cast_succ,add_smul,one_smul,add_comm]
  obtain ⟨n,hn,order⟩ := rootsPeriodic hp g
  have u := e n
  rw [order,rotateOne,sub_self,map_zero] at u
  exact (Submodule.Quotient.mk_eq_zero rational).mp
    ((smul_eq_zero.mp u.symm).resolve_left (Nat.cast_ne_zero.mpr hn.ne'))
end ArticleI
