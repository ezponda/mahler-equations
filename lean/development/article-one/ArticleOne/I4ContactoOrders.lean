import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import ArticleOne.I4ContactoOrbit
import Mathlib.GroupTheory.OrderOfElement
open Polynomial
namespace I4Contacto
variable {K : Type*} [Field K]
lemma highMove {a η : Kˣ} {s m p : ℕ} (hp : p.Prime) (hs : s ≠ 0)
    (low : s.factorization p < m) (e : η^s = 1) (h : p^m ∣ orderOf a) :
    p^m ∣ orderOf (η*a) := by
  by_cases z : orderOf (η*a) = 0
  · rw [z]; exact dvd_zero _
  let n := Nat.lcm s (orderOf (η*a))
  have u : η^n = 1 := orderOf_dvd_iff_pow_eq_one.mp
    ((orderOf_dvd_of_pow_eq_one e).trans (Nat.dvd_lcm_left _ _))
  have v : (η*a)^n = 1 := orderOf_dvd_iff_pow_eq_one.mp (Nat.dvd_lcm_right _ _)
  rw [mul_pow,u,one_mul] at v
  have t := (hp.pow_dvd_iff_le_factorization (Nat.lcm_ne_zero hs z)).mp
    (h.trans (orderOf_dvd_of_pow_eq_one v))
  rw [Nat.factorization_lcm hs z,Finsupp.sup_apply] at t
  exact (hp.pow_dvd_iff_le_factorization z).mpr ((le_max_iff.mp t).resolve_left low.not_ge)
open ArticleI.R2D1
lemma unitFiber [CharZero K] [IsAlgClosed K] (s : ℕ) (hs : 0 < s) :
    ∃ H : Finset Kˣ, H.card = s ∧ ∀ η ∈ H, η^s = 1 := by
  classical
  let T := powerFiber s (1 : K)
  have e (x : T) : x.val^s = 1 := (mem_powerFiber hs).mp x.property
  have nz (x : T) : x.val ≠ 0 := by
    intro z
    have := e x
    rw [z,zero_pow hs.ne'] at this
    exact zero_ne_one this
  let f := fun x : T => Units.mk0 x.val (nz x)
  refine ⟨T.attach.image f,?_,?_⟩
  · rw [Finset.card_image_of_injOn,Finset.card_attach]
    · exact card_powerFiber hs one_ne_zero
    · intro x _ y _ h
      exact Subtype.ext (congrArg Units.val h)
  · intro η h
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp h
    apply Units.ext
    rw [Units.val_pow_eq_pow_val]
    exact e x

variable {ι : Type*} [Fintype ι]
theorem zeroOrders [CharZero K] [IsAlgClosed K] {p m c l : ℕ}
    (hp : p.Prime) (loss : l+c < m) (G : Subgroup Kˣ) [Fintype G]
    (s f : ι → ℕ) (P Q : ι → K[X]) (sn : ∀ i, s i ≠ 0) (fn : ∀ i, f i ≠ 0)
    (conduct : ∀ i, (f i).factorization p ≤ c)
    (poles : ∀ i (a : Kˣ), (Q i).eval ((a : K)^(s i)) = 0 → orderOf a ∣ s i*f i)
    (small : ∀ ξ : G, let F := ∑ i, pull (s i) (P i) (Q i)
                      (rot ξ.val F-F).denom.natDegree < p^l) :
    ∃ U : RatFunc K, (∀ ξ : G, rot ξ.val U = U) ∧ Reg 0 U ∧
      RatFunc.eval (RingHom.id K) 0 U = 0 ∧ U.intDegree ≤ 0 ∧
      ∀ a : Kˣ, p^m ∣ orderOf a → Reg (a : K) ((∑ i, pull (s i) (P i) (Q i))-U) := by
  obtain ⟨H,card,pow⟩ := unitFiber (K := K) (p^l) (pow_pos hp.pos _)
  apply zeroSlopePull G s P Q (fun a => p^m ∣ orderOf a) H _ (by rwa [card])
  intro a ha η he i
  have kill (b : Kˣ) (h : p^m ∣ orderOf b) (z : (Q i).eval ((b : K)^s i) = 0) :
      η^s i = 1 := by
    have t := (hp.pow_dvd_iff_le_factorization (mul_ne_zero (sn i) (fn i))).mp
      (h.trans (poles i b z))
    rw [Nat.factorization_mul (sn i) (fn i),Finsupp.add_apply] at t
    apply orderOf_dvd_iff_pow_eq_one.mp
    apply (orderOf_dvd_of_pow_eq_one (pow η he)).trans
    rw [hp.pow_dvd_iff_le_factorization (sn i)]
    have := conduct i
    omega
  by_cases u : η^s i = 1
  · exact Or.inl u
  right
  have low : (p^l).factorization p < m := by rw [Nat.factorization_pow_self hp]; omega
  exact ⟨fun z => u (kill _ (highMove hp (pow_ne_zero _ hp.ne_zero) low (pow η he) ha) z),
    fun z => u (kill a ha z)⟩

theorem positiveOrders [CharZero K] [IsAlgClosed K] {τ : Type*} [Fintype τ]
    {s : ℕ} (hs : 0 < s) (ζ : Kˣ) (J : Finset ℕ) (m : ℕ → ℕ)
    (pr : ∀ j ∈ J, Nat.Prime j) (high : ∀ j ∈ J, j^(m j) ∣ orderOf ζ)
    (loss : ∀ j ∈ J, s.factorization j < m j)
    (A : ι → K[X]) (width : ∀ i, (A i).natDegree < s) (k : ℕ)
    (d f : ι → τ → ℕ) (P Q : ι → τ → K[X]) (hq : ∀ i t, Q i t ≠ 0)
    (ρ : ι → τ → Kˣ) (primeTo : ∀ i t j, j ∈ J → Nat.Coprime j (orderOf (ρ i t)))
    (poles : ∀ i t (a : Kˣ), (Q i t).eval ((a : K)^d i t) = 0 →
      orderOf (ρ i t*a) ∣ d i t*f i t)
    (support : ∀ i t, (∀ j ∈ J, j^(m j) ∣ d i t*f i t) → s ∣ d i t)
    (h : ∀ a : K, a^s = (ζ : K)^s → Reg a
      (∑ i, emb (A i) * ∑ t, pull (d i t) (P i t) (Q i t))) :
    ∀ a : K, a^s = (ζ : K)^s → Reg a
      (∑ i, emb (row k A i) * ∑ t, pull (d i t) (P i t) (Q i t)) := by
  apply pullRows hs (pow_ne_zero _ ζ.ne_zero) A width k d P Q hq _ h
  intro i t
  by_cases dv : s ∣ d i t
  · exact Or.inl dv
  right
  intro a ha z
  have nz : a ≠ 0 := by
    intro e
    rw [e,zero_pow hs.ne'] at ha
    exact pow_ne_zero s ζ.ne_zero ha.symm
  let b := Units.mk0 a nz
  have eq : b^s = ζ^s := by
    apply Units.ext
    rw [Units.val_pow_eq_pow_val,Units.val_pow_eq_pow_val]
    exact ha
  have e : (b/ζ)^s = 1 := by rw [div_pow,eq,div_self']
  apply dv
  apply support
  intro j hj
  have hb := highMove (pr j hj) hs.ne' (loss j hj) e (high j hj)
  rw [div_mul_cancel] at hb
  have u := orderOf_dvd_iff_pow_eq_one.mp (poles i t b z)
  have v : b^(d i t*f i t * orderOf (ρ i t)) = 1 := by
    have r := congrArg (fun x : Kˣ => x^(orderOf (ρ i t))) u
    rw [← pow_mul,mul_pow,pow_mul (ρ i t),pow_right_comm,pow_orderOf_eq_one,
      one_pow,one_mul,one_pow] at r
    exact r
  exact ((primeTo i t j hj).pow_left _).dvd_of_dvd_mul_right
    (hb.trans (orderOf_dvd_of_pow_eq_one v))
