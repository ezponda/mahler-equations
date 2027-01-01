import Exact.PrimitiveBands

/-! Uniform occupied blocks and arbitrary fixed savings for the slow rows.
The same cut v*n is used for every row, including moving combinations. -/
noncomputable section
namespace ArticleI.PrimitiveBands
open scoped Classical
variable {T : Alphabet} {L : Labels} {I : Type} [Fintype I]
variable {s : Axis T} {f : I → Series} (r : PrimitiveBands s L f)

theorem weightLimits (j : L) (c : I → K) (a : T →₀ ℕ)
    (nz : MvPowerSeries.coeff a (r.frac j c) ≠ 0) :
    s.v*a s.y ≤ s.u*a s.x + r.cost := by
  have h := (r.origin j c a nz).1
  simp only [bottom,Axis.tag] at h
  omega

theorem slowTail (J : ℕ) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ c ∈ r.slow, ∀ j a, MvPowerSeries.coeff a (r.frac j c) ≠ 0 →
      a s.x < s.v*n → a s.y ≤ s.u*(n-J) := by
  let W := r.cost+s.u*s.v*J
  let H := r.cost + W*(2*r.width)
  refine ⟨J+r.cost+H+1,?_⟩
  intro n hn c hc j a nz lt
  by_contra! big
  let w := ((s.tag a).1 - r.bottom).toNat
  have lo := (r.origin j c a nz).1
  have eq : r.bottom + w = (s.tag a).1 := by unfold w;omega
  have e : r.row j (s.tag a).2 w c = s.band (s.tag a) (r.frac j c) := by
    simp [row,eq]
  have bd : a s.x ≤ r.cost + w*(2*r.width) :=
    slowBound (r.recurrence j (s.tag a).2) (w:=w) (v:=c)
      (by rw [e];exact (r.slowIff c).mp hc j _)
      (by rw [e,s.extract];exact nz)
  have by' := Nat.mul_lt_mul_of_pos_left big s.pv
  rw [← Nat.mul_assoc,Nat.mul_comm s.v s.u,Nat.mul_sub] at by'
  have bx := Nat.mul_lt_mul_of_pos_left lt s.pu
  rw [← Nat.mul_assoc] at bx
  simp only [bottom,Axis.tag] at eq
  have le : w ≤ W := by unfold W;omega
  have ax : a s.x ≤ H := bd.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ le) _)
  have pay : s.v*a s.y ≤ s.u*H + r.cost :=
    (r.weightLimits j c a nz).trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ ax) _)
  have h1 : H + r.cost < n-J := by omega
  have h2 := Nat.mul_lt_mul_of_pos_left h1 s.pu
  rw [Nat.mul_add] at h2
  have h3 := Nat.le_mul_of_pos_left (n-J) s.pv
  have h4 := Nat.mul_le_mul_left s.u h3
  rw [← Nat.mul_assoc,Nat.mul_sub (s.u*s.v)] at h4
  have h5 := Nat.le_mul_of_pos_left r.cost s.pu
  omega

theorem uniformBlock :
    ∃ B : ℕ, ∀ c, c ∉ r.slow → ∀ n ≥ B, ∃ j a,
      MvPowerSeries.coeff a (r.frac j c) ≠ 0 ∧ n ≤ a s.x ∧ a s.x < n+B ∧
        s.u*a s.x ≤ s.v*a s.y+B := by
  let Z := L × ↥r.pool
  let E (z : Z) := (s.tag z.2.val).2
  choose b l hit using fun z : Z => fastBound (r.recurrence z.1 (E z))
  let B := Finset.univ.sup fun z => b z+l z
  refine ⟨B,fun c miss n hn => ?_⟩
  rw [r.slowIff] at miss
  push Not at miss
  obtain ⟨j,t,nt⟩ := miss
  have ne : s.band t (r.frac j c) ≠ 0 := fun h => nt (h.symm ▸ polynomialBands.zero_mem)
  obtain ⟨k,hk⟩ : ∃ k, PowerSeries.coeff k (s.band t (r.frac j c)) ≠ 0 := by
    by_contra! h
    exact ne (PowerSeries.ext fun k => by rw [h,map_zero])
  obtain ⟨a,rfl,_,na⟩ := s.locate hk
  obtain ⟨low,d,hd,ed⟩ := r.origin j c a na
  let z : Z := (j,⟨d,hd⟩)
  have le : b z+l z ≤ B := Finset.le_sup (f:=fun z => b z+l z) (Finset.mem_univ z)
  have e : ∃ i, r.row z.1 (E z) i c ∉ polynomialBands := by
    use ((s.tag a).1-r.bottom).toNat
    have e : r.bottom + (↑((s.tag a).1-r.bottom).toNat : ℤ) = (s.tag a).1 := by omega
    simpa only [row,LinearMap.comp_apply,e,E,z,ed,Prod.mk.eta] using nt
  obtain ⟨w,hw,k,kl,kh,nz⟩ := hit z c e n (by omega)
  change PowerSeries.coeff k (s.band (r.bottom+w,E z) (r.frac z.1 c)) ≠ 0 at nz
  obtain ⟨a,g,ax,nz⟩ := s.locate nz
  have m := congrArg Prod.fst g
  simp only [Axis.tag,bottom] at m
  exact ⟨z.1,a,nz,by omega,by omega,by omega⟩

theorem fastTail :
    ∃ H : ℕ, ∀ n ≥ H, ∀ c, c ∉ r.slow → ∃ j a,
      MvPowerSeries.coeff a (r.frac j c) ≠ 0 ∧ a s.x < s.v*n ∧
        s.v*(n-H) ≤ a s.x ∧ s.u*(n-H) ≤ a s.y := by
  obtain ⟨B,h⟩ := r.uniformBlock
  let H := 2*B+s.u*B+B
  refine ⟨H,fun n hn c miss => ?_⟩
  have h1 := Nat.le_mul_of_pos_left n s.pv
  have h2 := Nat.le_mul_of_pos_left H s.pv
  have h3 := Nat.le_mul_of_pos_left H (Nat.mul_pos s.pv s.pu)
  unfold H at hn h2 h3
  obtain ⟨j,a,z,l,u,le⟩ := h c miss (s.v*n-B) (by omega)
  refine ⟨j,a,z,by omega,by rw [Nat.mul_sub];unfold H;omega,?_⟩
  apply Nat.le_of_mul_le_mul_left _ s.pv
  have d := Nat.mul_le_mul_left s.u l
  rw [Nat.mul_sub,← Nat.mul_assoc,Nat.mul_comm s.u s.v] at d
  rw [← Nat.mul_assoc,Nat.mul_sub]
  unfold H
  omega
end ArticleI.PrimitiveBands
