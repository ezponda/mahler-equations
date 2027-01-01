import ArticleOne.I4Dispersa
noncomputable section
namespace I4Dispersa
open Finset
open Matrix
variable {R k I J : Type} [CommRing R] [Field k] [Fintype I] [Fintype J]

theorem liftRank (A : Matrix I J R) (red : R →+* k) (onto : Function.Surjective red)
    (emb : R →+* ℂ) (faith : Function.Injective emb)
    (h : Function.Injective (A.map red).mulVec) :
    Function.Injective (A.map emb).mulVec := by
  classical
  obtain ⟨L,hl⟩ := (toLin' (A.map red)).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr h)
  have e := congrArg LinearMap.toMatrix' hl
  rw [LinearMap.toMatrix'_comp,LinearMap.toMatrix'_toLin',LinearMap.toMatrix'_id] at e
  choose b hb using fun i j => onto (LinearMap.toMatrix' L i j)
  let B : Matrix J I R := Matrix.of b
  have eb : B.map red = LinearMap.toMatrix' L := by ext i j; exact hb i j
  have nz : (B*A).det ≠ 0 := by
    intro hz
    have hh := congrArg red hz
    rw [red.map_det, RingHom.mapMatrix_apply, Matrix.map_mul, eb,e,det_one,map_zero] at hh
    exact one_ne_zero hh
  have hn : (B.map emb * A.map emb).det ≠ 0 := by
    rw [← Matrix.map_mul, ← RingHom.mapMatrix_apply, ← emb.map_det]
    exact fun eq => nz (faith (eq.trans (map_zero emb).symm))
  intro x y he
  apply mulVec_injective_of_det_ne_zero hn
  rw [← mulVec_mulVec,← mulVec_mulVec,he]

theorem liftContact {N : ℕ} (A : Matrix (Fin (N+1)) J R)
    (red : R →+* k) (onto : Function.Surjective red)
    (emb : R →+* ℂ) (faith : Function.Injective emb)
    (h : ∀ v : J → k, v ≠ 0 → ∃ i, ((A.map red) *ᵥ v) i ≠ 0)
    (v : J → ℂ) (hv : v ≠ 0) : ∃ i, ((A.map emb) *ᵥ v) i ≠ 0 := by
  have inj : Function.Injective (A.map red).mulVec := by
    intro x y he
    by_contra ne
    obtain ⟨i,hi⟩ := h (x-y) (sub_ne_zero.mpr ne)
    rw [mulVec_sub,he,sub_self] at hi
    exact hi rfl
  by_contra! hz
  apply hv
  apply liftRank A red onto emb faith inj
  rw [mulVec_zero]
  exact funext hz
end I4Dispersa
