import Core.Return182
noncomputable section
namespace II183
open II106 II107 II108 Filter A152
variable {K Ω : Type} [Field K] [CharZero K] [NormedField Ω] [Algebra K Ω] {l q : ℕ} [Fact l.Prime]
    {I : Type} {G : I → Type}
    {L C : Type} [NormedField L] [Field C] [IsAlgClosed C] [CharP C l]
    [Algebra (ZMod l) C]

set_option maxHeartbeats 450000 in
omit [IsAlgClosed C] [CharP C l] [Algebra (ZMod l) C] in
theorem eventualGood (t : Data l q I G) (N : I → Set (K × K))
    (j : K →+* L) (α : K) (hq : 2 ≤ q) (test : tests C t)
    (ha : 0 < ‖algebraMap K Ω α‖) (hz : ‖algebraMap K Ω α‖ < 1)
    (perm : ∀ i, ∀ x ∈ N i, ‖j x.1‖ = 1 ∧ ‖j x.2‖ < 1)
    (v : ℕ → Index q G N → Ω)
    (m : ℕ) (z : Fin m → Index q G N)
    (indep : ∀ H, AlgebraicIndependent K (fun u : Good t N α H => v H u.val)) :
    ∀ᶠ H : ℕ in atTop, AlgebraicIndependent K
      (fun u : {u : Index q G N // ∃ i, u.val.1 = (z i).val.1} => v H u.val) := by
  have ev (i : Fin m) : ∀ᶠ H : ℕ in atTop, pivot t N α H (z i).val.1 := by
    let b := (z i).val.1
    have hb : t.B b.1 ≠ 0 := by
      intro he
      have h := test.1 b.1
      simp [he,red] at h
    have hx : b.2.val.1 ≠ 0 := by
      intro he
      have h := (perm _ _ b.2.property).1
      rw [he,map_zero,norm_zero] at h
      exact zero_ne_one h
    exact II181.eventual t b.1 b.2.val hq hb hx α ha hz
  filter_upwards [eventually_all.mpr ev] with H hH
  let e : {u : Index q G N // ∃ i, u.val.1 = (z i).val.1} → Good t N α H := fun u => ⟨u.val,by
    obtain ⟨i,hi⟩ := u.property
    rw [hi]; exact hH i⟩
  have inj : Function.Injective e := fun _ _ he => Subtype.ext (congrArg (fun x : Good t N α H => x.val) he)
  exact (indep H).comp e inj

variable [NormedAlgebra ℚ_[l] L] [IsAlgClosure ℚ_[l] L]
    [Algebra.IsAlgebraic (ZMod l) C] [IsAlgClosed K] [Algebra.IsAlgebraic ℚ K]
    [CompleteSpace Ω] {p : ℕ} [Fact p.Prime] [NormedAlgebra ℚ_[p] Ω] [IsUltrametricDist Ω]
include p in
theorem terminalFinite (t : Data l q I G) (N : I → Set (K × K))
    (j : K →+* L) (α : K) (hK : ∀ t, KollarStatement C (Option (Fin t)))
    (hL : ∀ t, HilbertLowerStatement C (Option (Fin t)))
    (hq : 2 ≤ q) (cop : Nat.Coprime q l) (test : tests C t)
    (ha : 0 < ‖algebraMap K Ω α‖) (hz : ‖algebraMap K Ω α‖ < 1)
    (perm : ∀ i, ∀ x ∈ N i, ‖j x.1‖ = 1 ∧ ‖j x.2‖ < 1)
    (F : ∀ b : Block N, G b.1 → Germ K)
    (sol : ∀ b g, solves t b.1 b.2.val g (F b g))
    (m : ℕ) (z : Fin m → Index q G N) :
    ∀ᶠ H : ℕ in atTop, AlgebraicIndependent K
      (fun u : {u : Index q G N // ∃ i, u.val.1 = (z i).val.1} => II181.valAt N Ω α F H u.val) := by
  obtain ⟨w⟩ := II155.setup C hq
  have ct := II182.cor182 t j N F hq cop test w perm sol hK hL
  apply eventualGood t N j α hq test ha hz perm (II181.valAt N Ω α F) m z
  intro H
  exact II181.bridge (fun k (u : Good t N α H) => II181.valAt N Ω α F k u.val) H q hq
    (fun E _ _ => II180.criterion (r:=p))
    (II181.build (p:=p) F (activeOfTests t j test perm) hq cop ha hz sol ct H)

theorem terminalInfinite [Algebra K ℂ] (t : Data l q I G) (N : I → Set (K × K))
    (j : K →+* L) (α : K) (hK : ∀ t, KollarStatement C (Option (Fin t)))
    (hL : ∀ t, HilbertLowerStatement C (Option (Fin t)))
    (hq : 2 ≤ q) (cop : Nat.Coprime q l) (test : tests C t)
    (ha : 0 < ‖algebraMap K ℂ α‖) (hz : ‖algebraMap K ℂ α‖ < 1)
    (perm : ∀ i, ∀ x ∈ N i, ‖j x.1‖ = 1 ∧ ‖j x.2‖ < 1)
    (F : ∀ b : Block N, G b.1 → Germ K)
    (sol : ∀ b g, solves t b.1 b.2.val g (F b g))
    (m : ℕ) (z : Fin m → Index q G N) :
    ∀ᶠ H : ℕ in atTop, AlgebraicIndependent K
      (fun u : {u : Index q G N // ∃ i, u.val.1 = (z i).val.1} => II181.valAt N ℂ α F H u.val) := by
  obtain ⟨w⟩ := II155.setup C hq
  have ct := II182.cor182 t j N F hq cop test w perm sol hK hL
  apply eventualGood t N j α hq test ha hz perm (II181.valAt N ℂ α F) m z
  intro H
  exact II106.bridge (fun k (u : Good t N α H) => II181.valAt N ℂ α F k u.val) H q hq
    (fun E _ _ => II117.arithmetic q)
    (II108.buildPrinted F (activeOfTests t j test perm) hq cop ha hz sol II109.height ct H)

end II183
