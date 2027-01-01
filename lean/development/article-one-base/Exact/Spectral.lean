import Exact.Expansion

/-! Section 7.4. Simultaneous eigenforms separate points in any
representation of an abelian torsion group over the coefficient field. -/
noncomputable section
namespace ArticleI
open Finset
variable {G V : Type} [CommGroup G] [AddCommGroup V] [Module K V]

def periodicAction (G : Type) [CommGroup G] := ∀ g : G, ∃ n : ℕ, 0 < n ∧ g^n = 1

def stableUnder (ρ : G →* Module.End K V) (J : Submodule K V) :=
  ∀ g : G, ∀ x ∈ J, ρ g x ∈ J

theorem maximalAvoiding (ρ : G →* Module.End K V) {x : V} (hx : x ≠ 0) :
    ∃ J : Submodule K V, Maximal (fun J => stableUnder ρ J ∧ x ∉ J) J := by
  let S := {J : Submodule K V | stableUnder ρ J ∧ x ∉ J}
  have e : (⊥ : Submodule K V) ∈ S := by simp [S,stableUnder,hx]
  suffices ∃ J, ⊥ ≤ J ∧ Maximal (fun J => J ∈ S) J by
    obtain ⟨J,_,h⟩ := this
    exact ⟨J,h⟩
  apply zorn_le_nonempty₀ S _ _ e
  intro c hc chain J hJ
  let : Nonempty ↥c := ⟨⟨J,hJ⟩⟩
  let U := ⨆ j : ↥c, j.val
  have mem (v) : v ∈ U ↔ ∃ j : ↥c, v ∈ j.val :=
    Submodule.mem_iSup_of_directed _ chain.directedOn.directed_val
  refine ⟨U,⟨?_,?_⟩,fun i hi v hv => (mem v).mpr ⟨⟨i,hi⟩,hv⟩⟩
  · intro g y hy
    obtain ⟨j,h⟩ := (mem y).mp hy
    exact (mem _).mpr ⟨j,(hc j.property).1 g _ h⟩
  · intro he
    obtain ⟨j,h⟩ := (mem x).mp he
    exact (hc j.property).2 h

def cyclicSum (ρ : G →* Module.End K V) (g : G) (n : ℕ) (u : K) : Module.End K V :=
  ∑ i ∈ range n, u^i • ρ (g^i)

theorem cyclicIdentity (ρ : G →* Module.End K V) (g : G) {n : ℕ} (hn : 0 < n)
    {w : K} (hw : IsPrimitiveRoot w n) (x : V) :
    ∑ j ∈ range n, cyclicSum ρ g n (w^j) x = (n:K) • x := by
  simp only [cyclicSum,LinearMap.sum_apply,LinearMap.smul_apply]
  rw [sum_comm,sum_eq_single 0]
  · simp [Nat.cast_smul_eq_nsmul]
  · intro i hi ne
    have e : ∑ j ∈ range n, (w^j)^i = 0 := by
      simp_rw [← pow_mul,mul_comm _ i,pow_mul]
      rw [geom_sum_eq (hw.pow_ne_one_of_pos_of_lt ne (mem_range.mp hi)),
        ← pow_mul,mul_comm,pow_mul,hw.pow_eq_one,one_pow,sub_self,zero_div]
    rw [← Finset.sum_smul,e,zero_smul]
  · simp [hn]

theorem cyclicShift (ρ : G →* Module.End K V) {g : G} {n : ℕ} {u : K}
    (eg : g^n = 1) (eu : u^n = 1) (v : V) :
    u • cyclicSum ρ g n u (ρ g v) = cyclicSum ρ g n u v := by
  let f := fun i : ℕ => u^i • ρ (g^i) v
  have e := Finset.sum_range_sub f n
  rw [Finset.sum_sub_distrib,show f n = f 0 by simp only [f,eg,eu,pow_zero],sub_self,sub_eq_zero] at e
  simpa only [cyclicSum,LinearMap.sum_apply,LinearMap.smul_apply,Finset.smul_sum,smul_smul,
    f,pow_succ' u,pow_succ g,map_mul,Module.End.mul_apply] using e

theorem scalarModulo (ρ : G →* Module.End K V) (per : periodicAction G)
    {x : V} {J : Submodule K V} (max : Maximal (fun I => stableUnder ρ I ∧ x ∉ I) J)
    (g : G) : ∃ a : K, ∀ v, ρ g v - a • v ∈ J := by
  obtain ⟨n,hn,eg⟩ := per g
  let : NeZero n := ⟨hn.ne'⟩
  obtain ⟨w,hw⟩ := (enoughK n).prim
  have sel : ∃ j, cyclicSum ρ g n (w^j) x ∉ J := by
    by_contra! h
    have mem := J.sum_mem (t:=range n) (fun j _ => h j)
    rw [cyclicIdentity ρ g hn hw] at mem
    have nz : (n:K) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    exact max.1.2 (by simpa only [inv_smul_smul₀ nz] using J.smul_mem (n:K)⁻¹ mem)
  obtain ⟨j,avoid⟩ := sel
  let u := w^j
  let T := cyclicSum ρ g n u
  have stable : stableUnder ρ (J.comap T) := by
    intro a v hv
    have eq : T (ρ a v) = ρ a (T v) := by
      simp only [T,cyclicSum,LinearMap.sum_apply,LinearMap.smul_apply,map_sum,map_smul]
      apply Finset.sum_congr rfl
      intro i _
      rw [← Module.End.mul_apply,← map_mul,mul_comm, map_mul,Module.End.mul_apply]
    rw [Submodule.mem_comap,eq]
    exact max.1.1 _ _ hv
  have sub : J ≤ J.comap T := by
    intro y hy
    simp only [Submodule.mem_comap,T,cyclicSum,LinearMap.sum_apply,LinearMap.smul_apply]
    exact J.sum_mem (fun i _ => J.smul_mem _ (max.1.1 _ _ hy))
  have back := max.2 (show stableUnder ρ (J.comap T) ∧ x ∉ J.comap T from ⟨stable,avoid⟩) sub
  have eu : u^n = 1 := by rw [show u = w^j from rfl,← pow_mul,mul_comm,pow_mul,hw.pow_eq_one,one_pow]
  have nz : u ≠ 0 := by intro e; simp [e,zero_pow hn.ne'] at eu
  refine ⟨u⁻¹,fun v => back ?_⟩
  rw [Submodule.mem_comap,map_sub,map_smul]
  have e := congrArg (fun z : V => u⁻¹ • z) (cyclicShift ρ eg eu v)
  simp only [inv_smul_smul₀ nz] at e
  rw [show T (ρ g v) = _ from e,show T = cyclicSum ρ g n u from rfl,sub_self]
  exact J.zero_mem

theorem dualOne {x : V} (hx : x ≠ 0) : ∃ l : V →ₗ[K] K, l x = 1 := by
  let f := LinearMap.toSpanSingleton K V x
  have inj : Function.Injective f := by
    intro a b e
    exact smul_left_injective K hx e
  obtain ⟨l,h⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr inj)
  exact ⟨l,by simpa [f] using LinearMap.congr_fun h 1⟩

theorem eigenform (ρ : G →* Module.End K V) (per : periodicAction G)
    {x : V} (hx : x ≠ 0) :
    ∃ (l : V →ₗ[K] K) (χ : G →* K), l x = 1 ∧ ∀ g y, l (ρ g y) = χ g * l y := by
  obtain ⟨J,h⟩ := maximalAvoiding ρ hx
  choose a e using scalarModulo ρ per h
  have nz : J.mkQ x ≠ 0 := mt (Submodule.Quotient.mk_eq_zero J).mp h.1.2
  obtain ⟨b,hb⟩ := dualOne nz
  let l := b.comp J.mkQ
  have l1 : l x = 1 := hb
  have f (g : G) (v : V) : l (ρ g v) = a g * l v := by
    have eq : J.mkQ (ρ g v) = J.mkQ (a g • v) := (Submodule.Quotient.eq J).mpr (e g v)
    simp only [l,LinearMap.comp_apply,eq,map_smul,smul_eq_mul]
  have unit := f 1 x
  rw [map_one,Module.End.one_apply,l1,mul_one] at unit
  refine ⟨l,⟨⟨a,unit.symm⟩,?_⟩,l1,f⟩
  intro g t
  change a (g*t) = a g * a t
  have u := f (g*t) x
  rw [map_mul,Module.End.mul_apply,f,f,l1,mul_one,mul_one] at u
  exact u.symm
end ArticleI
