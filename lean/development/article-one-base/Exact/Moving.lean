import Exact.Modes

/-! Division-free pivoting for moving subspaces. Only one scalar
nonvanishing condition is carried through the induction. -/
noncomputable section
namespace ArticleI
variable {G V Z : Type} [CommGroup G] [AddCommGroup V] [Module K V]
  [AddCommGroup Z] [Module K Z]

def pivot (c : Z →ₗ[K] K) (x : Z) (l : Z →ₗ[K] K) : c.ker →ₗ[K] Z :=
  l x • c.ker.subtype - (LinearMap.toSpanSingleton K Z x).comp (l.comp c.ker.subtype)

theorem pivotEval (c : Z →ₗ[K] K) (x : Z) (l : Z →ₗ[K] K) (y : c.ker) :
    pivot c x l y = l x • y.val - l y.val • x := rfl

theorem pivotInj (c : Z →ₗ[K] K) {x : Z} (cx : c x = 1)
    {l : Z →ₗ[K] K} (nz : l x ≠ 0) {y : c.ker} (h : pivot c x l y = 0) : y = 0 := by
  rw [pivotEval] at h
  have t := congrArg c h
  rw [map_sub,map_smul,map_smul,cx,LinearMap.mem_ker.mp y.property,smul_zero,
    smul_eq_mul,mul_one,zero_sub,map_zero,neg_eq_zero] at t
  rw [t,zero_smul,sub_zero] at h
  exact Subtype.ext ((smul_eq_zero.mp h).resolve_left nz)

theorem pivotRecover (c : Z →ₗ[K] K) {x : Z} (cx : c x = 1)
    (T : Z →ₗ[K] V) (b : V →ₗ[K] K) (nz : b (T x) ≠ 0)
    (h : ∀ y, T (pivot c x (b.comp T) y) = 0 → y = 0) :
    ∀ z, T z = 0 → z = 0 := by
  intro z hz
  let y : c.ker := ⟨z - c z • x,by simp [LinearMap.mem_ker,cx]⟩
  have e : T y.val = -(c z • T x) := by simp [y,hz]
  have zero : y = 0 := by
    apply h
    rw [pivotEval,map_sub,map_smul,map_smul,LinearMap.comp_apply,LinearMap.comp_apply,e,
      map_neg,map_smul,neg_smul,smul_neg,smul_smul,smul_eq_mul,mul_comm,sub_self]
  have eq : z = c z • x := sub_eq_zero.mp (congrArg Subtype.val zero)
  have f : c z • T x = 0 := by rw [← map_smul,← eq,hz]
  have ne : T x ≠ 0 := fun g => nz (by rw [g,map_zero])
  rw [eq,(smul_eq_zero.mp f).resolve_right ne,zero_smul]

def movingMap (ρ : G →* Module.End K V) (A B : G → Z →ₗ[K] V) (g : G) : Z →ₗ[K] V :=
  (ρ g).comp (A g) + B g

theorem pivotFourier (c : Z →ₗ[K] K) (x : Z) {A : G → Z →ₗ[K] V} {l : G → Z →ₗ[K] K}
    (a : ∀ z, Fourier (fun g => A g z)) (f : ∀ z, Fourier (fun g => l g z)) (y : c.ker) :
    Fourier (fun g => A g (pivot c x (l g) y)) := by
  simp only [pivotEval,map_sub,map_smul]
  exact subModes (scaleModes (f x) (a _)) (scaleModes (f _) (a _))

theorem movingWitness (ρ : G →* Module.End K V) {S : Submodule K V} (esc : EscapesOn ρ S)
    (U : Submodule K V) [FiniteDimensional K U] (A B : G → Z →ₗ[K] V)
    (a : ∀ z, Fourier (fun g => A g z)) (inside : ∀ g z, A g z ∈ S) (stay : ∀ g z, B g z ∈ U)
    (w : G → K) (fw : Fourier w) (live : ∃ g, w g ≠ 0)
    (inj : ∀ g, w g ≠ 0 → ∀ z, A g z = 0 → B g z = 0 → z = 0)
    {x : Z} (hx : x ≠ 0) : ∃ g, w g ≠ 0 ∧ movingMap ρ A B g x ≠ 0 := by
  by_contra! h
  obtain ⟨_,m⟩ := scaleModes fw (a x)
  have sub (g) : ρ g (w g • A g x) ∈ U := by
    by_cases hz : w g = 0
    · simp [hz]
    have eq : ρ g (A g x) = -B g x := eq_neg_of_add_eq_zero_left (h g hz)
    rw [map_smul,eq]
    exact U.smul_mem _ (U.neg_mem (stay g x))
  obtain ⟨g,nz⟩ := live
  have e := (smul_eq_zero.mp (modeEscape ρ esc m (fun _ => S.smul_mem _ (inside _ _)) U sub g)).resolve_left nz
  have t : ρ g (A g x) + B g x = 0 := h g nz
  rw [e,map_zero,zero_add] at t
  exact hx (inj g nz x e t)

theorem movingInjective (ρ : G →* Module.End K V) (per : periodicAction G) {S : Submodule K V} (esc : EscapesOn ρ S)
    (U : Submodule K V) [FiniteDimensional K U] (n : ℕ) :
    ∀ (Y : Type) [AddCommGroup Y] [Module K Y] [FiniteDimensional K Y],
    Module.finrank K Y ≤ n → ∀ (A B : G → Y →ₗ[K] V),
    (∀ z, Fourier (fun g => A g z)) → (∀ z, Fourier (fun g => B g z)) →
    (∀ g z, A g z ∈ S) → (∀ g z, B g z ∈ U) → ∀ w : G → K, Fourier w → (∃ g, w g ≠ 0) →
    (∀ g, w g ≠ 0 → ∀ z, A g z = 0 → B g z = 0 → z = 0) →
    ∃ g, w g ≠ 0 ∧ ∀ z, movingMap ρ A B g z = 0 → z = 0 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro Y _ _ _ dim A B a b inside stay w fw live inj
    by_cases trivial : ∀ z : Y, z = 0
    · obtain ⟨g,ng⟩ := live
      exact ⟨g,ng,fun z _ => trivial z⟩
    push Not at trivial
    obtain ⟨x,hx⟩ := trivial
    obtain ⟨c,cx⟩ := dualOne hx
    obtain ⟨g,hg,ne⟩ := movingWitness ρ esc U A B a inside stay w fw live inj hx
    obtain ⟨l,χ,u,e⟩ := eigenform ρ per ne
    let row := fun t => l.comp (movingMap ρ A B t)
    have f (z) : Fourier (fun t => row t z) := by
      simp only [row,movingMap,LinearMap.comp_apply,LinearMap.add_apply,map_add,e]
      exact addModes (multiplyMode (mappedModes (a z) l) χ) (mappedModes (b z) l)
    let P := fun t => pivot c x (row t)
    let w' := fun t => w t * row t x
    have low : Module.finrank K c.ker < n :=
      lt_of_lt_of_le (Submodule.finrank_lt (LinearMap.ker_eq_top.not.mpr
        (fun h => by simp [h] at cx))) dim
    have fx : row g x = 1 := u
    have present : ∃ t, w' t ≠ 0 := ⟨g,by simp [w',fx,hg]⟩
    have h := ih _ low c.ker le_rfl (fun t => (A t).comp (P t)) (fun t => (B t).comp (P t))
      (pivotFourier c x a f) (pivotFourier c x b f) (fun t y => inside t (P t y)) (fun t y => stay t (P t y))
      w' (scaleModes fw (f x)) present (by
        intro t ht y ha hb
        exact pivotInj c cx (right_ne_zero_of_mul ht) (inj t (left_ne_zero_of_mul ht) _ ha hb))
    obtain ⟨t,nt,ht⟩ := h
    exact ⟨t,left_ne_zero_of_mul nt,pivotRecover c cx (movingMap ρ A B t) l
      (right_ne_zero_of_mul nt) ht⟩
end ArticleI
