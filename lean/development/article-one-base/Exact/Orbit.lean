import Exact.Spectral

/-! A finite-dimensional orbit satisfying a dilation recurrence under a
divisible torsion group must be fixed. Rotates of the initial vector need
not satisfy the same equation. -/
noncomputable section
namespace ArticleI
open scoped Classical
variable {G V : Type} [CommGroup G] [AddCommGroup V] [Module K V]

def divisiblePowers (G : Type) [CommGroup G] :=
  ∀ n : ℕ, 0 < n → ∀ g : G, ∃ t, t^n = g

def visible (ρ : G →* Module.End K V) (x : V) : Set (G →* K) :=
  {χ | χ ≠ 1 ∧ ∃ f : V →ₗ[K] K, ∀ g, f (ρ g x) = χ g}

theorem visibleFinite (ρ : G →* Module.End K V) (x : V)
    (U : Submodule K V) [FiniteDimensional K U] (stay : ∀ g, ρ g x ∈ U) :
    (visible ρ x).Finite := by
  let I := visible ρ x
  choose f e using fun χ : I => χ.property.2
  let L : (U →ₗ[K] K) →ₗ[K] G → K :=
    { toFun := fun b g => b ⟨ρ g x,stay g⟩
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  let a := fun χ : I => (f χ).comp U.subtype
  have eq : L ∘ a = fun χ : I => ⇑χ.val := by
    funext χ g
    exact e χ g
  apply Set.finite_coe_iff.mp
  apply LinearIndependent.finite (R:=K) (f:=a)
  apply LinearIndependent.of_comp L
  rw [eq]
  exact (linearIndependent_monoidHom G K).comp _ Subtype.val_injective

theorem visibleIfMoved (ρ : G →* Module.End K V) (per : periodicAction G)
    {x : V} {t : G} (h : ρ t x ≠ x) : (visible ρ x).Nonempty := by
  obtain ⟨l,χ,u,e⟩ := eigenform ρ per (sub_ne_zero.mpr h)
  rw [map_sub,e] at u
  have nz : l x ≠ 0 := by intro z; simp [z] at u
  refine ⟨χ,?_,(l x)⁻¹ • l,?_⟩
  · intro he
    simp [he] at u
  · intro g
    rw [LinearMap.smul_apply,e,smul_eq_mul,mul_comm (χ g),inv_mul_cancel_left₀ nz]

def shiftAction (G : Type) [CommGroup G] : G →* Module.End K (G → K) where
  toFun g := LinearMap.funLeft K K (fun t => t*g)
  map_one' := by apply LinearMap.ext; intro f; funext t; change f (t*1) = f t; rw [mul_one]
  map_mul' := by
    intro g h
    apply LinearMap.ext; intro f; funext t
    change f (t*(g*h)) = f (t*g*h)
    rw [mul_assoc]

theorem spectralProbe (per : periodicAction G) (χ : G →* K) :
    ∃ b : (G → K) →ₗ[K] K, b χ = 1 ∧
      ∀ (g : G) (f : G → K), b (fun t => f (t*g)) = χ g * b f := by
  have nz : (⇑χ : G → K) ≠ 0 := by
    intro e
    simpa using congrFun e 1
  obtain ⟨b,ψ,u,e⟩ := eigenform (shiftAction G) per nz
  have eq : ψ = χ := by
    ext1 g
    have d : shiftAction G g χ = (χ g) • ⇑χ := by
      funext t
      change χ (t*g) = χ g * χ t
      rw [map_mul,mul_comm]
    have w := e g χ
    rw [d,map_smul,smul_eq_mul,u,mul_one,mul_one] at w
    exact w.symm
  subst ψ
  exact ⟨b,u,e⟩

theorem pullCharacter (div : divisiblePowers G) {n : ℕ} (hn : 0 < n)
    (f : G → K) (χ : G →* K) (e : ∀ g : G, f (g^n) = χ g) :
    ∃ ψ : G →* K, ⇑ψ = f ∧ ψ^n = χ := by
  have one : f 1 = 1 := by simpa using e 1
  have mul (a b : G) : f (a*b) = f a * f b := by
    obtain ⟨g,rfl⟩ := div n hn a
    obtain ⟨t,rfl⟩ := div n hn b
    rw [← mul_pow,e,e,e,map_mul]
  let ψ : G →* K := ⟨⟨f,one⟩,mul⟩
  refine ⟨ψ,rfl,?_⟩
  ext1 g
  rw [MonoidHom.pow_apply,← map_pow]
  exact e g

theorem visiblePredecessor (ρ : G →* Module.End K V) (per : periodicAction G)
    (div : divisiblePowers G) {x : V} {χ : G →* K} (vis : χ ∈ visible ρ x)
    {ι : Type} (s : Finset ι) (d : ι → ℕ) (large : ∀ i ∈ s, 1 < d i)
    (T : ι → Module.End K V)
    (recEq : ∀ g, ρ g x = ∑ i ∈ s, T i (ρ (g^(d i)) x)) :
    ∃ ψ ∈ visible ρ x, ∃ n : ℕ, 1 < n ∧ ψ^n = χ := by
  obtain ⟨ne,l,e⟩ := vis
  obtain ⟨b,unit,probe⟩ := spectralProbe per χ
  let F (i : ι) : V →ₗ[K] (G → K) :=
    LinearMap.pi (fun t : G => (l.comp (T i)).comp (ρ (t^(d i))))
  have eq : ⇑χ = ∑ i ∈ s, F i x := by
    funext g
    rw [← e,recEq,map_sum,Finset.sum_apply]
    rfl
  rw [eq,map_sum] at unit
  obtain ⟨i,hi,nz⟩ := Finset.exists_ne_zero_of_sum_ne_zero (unit.trans_ne one_ne_zero)
  let a := b (F i x)
  let r := a⁻¹ • b.comp (F i)
  have f (g : G) : r (ρ (g^(d i)) x) = χ g := by
    have u : F i (ρ (g^(d i)) x) = fun t => F i x (t*g) := by
      funext t
      change l (T i (ρ (t^d i) (ρ (g^d i) x))) = l (T i (ρ ((t*g)^d i) x))
      rw [mul_pow,map_mul,Module.End.mul_apply]
    rw [show r = a⁻¹ • b.comp (F i) from rfl,LinearMap.smul_apply,LinearMap.comp_apply,u,
      probe,smul_eq_mul,mul_comm (χ g),inv_mul_cancel_left₀ (show a ≠ 0 from nz)]
  obtain ⟨ψ,funEq,pow⟩ := pullCharacter div (lt_trans Nat.zero_lt_one (large i hi))
    (fun g => r (ρ g x)) χ f
  refine ⟨ψ,⟨?_,r,fun g => (congrFun funEq g).symm⟩,d i,large i hi,pow⟩
  intro u
  apply ne
  rw [← pow,u,one_pow]

def beforeChar (ψ χ : G →* K) := ∃ n : ℕ, 1 < n ∧ ψ^n = χ

theorem noCharCycle (div : divisiblePowers G) {χ : G →* K} (ne : χ ≠ 1) :
    ¬beforeChar χ χ := by
  rintro ⟨n,hn,e⟩
  apply ne
  ext1 g
  obtain ⟨t,rfl⟩ := div (n-1) (by omega) g
  rw [MonoidHom.one_apply,map_pow]
  have z : χ t ≠ 0 := isUnit_iff_ne_zero.mp ((Group.isUnit t).map χ)
  apply mul_right_cancel₀ z
  rw [← pow_succ,Nat.sub_add_cancel hn.le,one_mul,← MonoidHom.pow_apply,e]

theorem finiteOrbitFixed (ρ : G →* Module.End K V) (per : periodicAction G)
    (div : divisiblePowers G) {x : V} (U : Submodule K V) [FiniteDimensional K U]
    (stay : ∀ g, ρ g x ∈ U) {ι : Type} (s : Finset ι) (d : ι → ℕ) (large : ∀ i ∈ s, 1 < d i)
    (T : ι → Module.End K V) (recEq : ∀ g, ρ g x = ∑ i ∈ s, T i (ρ (g^(d i)) x)) :
    ∀ g, ρ g x = x := by
  intro g
  by_contra ng
  let C := (visibleFinite ρ x U stay).toFinset
  have mem (χ) : χ ∈ C ↔ χ ∈ visible ρ x := Set.Finite.mem_toFinset _
  let pred := fun χ => C.filter (fun ψ => beforeChar ψ χ)
  obtain ⟨u,hu⟩ := visibleIfMoved ρ per ng
  obtain ⟨χ,hχ,lo⟩ := Finset.exists_min_image C (fun χ => (pred χ).card)
    ⟨u,(mem _).mpr hu⟩
  obtain ⟨ψ,hψ,n,hn,pow⟩ := visiblePredecessor ρ per div ((mem _).mp hχ) s d large T recEq
  have sub : pred ψ ⊂ pred χ := by
    constructor
    · intro t ht
      obtain ⟨h,m,hm,e⟩ := Finset.mem_filter.mp ht
      exact Finset.mem_filter.mpr ⟨h,m*n,one_lt_mul_of_lt_of_le hm hn.le,
        by rw [pow_mul,e,pow]⟩
    · intro back
      exact noCharCycle div hψ.1 (Finset.mem_filter.mp (back (show ψ ∈ pred χ from
        Finset.mem_filter.mpr ⟨(mem _).mpr hψ,n,hn,pow⟩))).2
  exact (not_lt_of_ge (lo ψ ((mem _).mpr hψ))) (Finset.card_lt_card sub)
end ArticleI
