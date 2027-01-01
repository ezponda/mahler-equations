import Exact.Orbit

/-! The group of p-power roots in the chosen embedding, including
the identity. Divisibility is proved in that group. -/
noncomputable section
namespace ArticleI

def rootsGroup (p : ℕ) : Subgroup Kˣ where
  carrier := {u | ∃ n : ℕ, u^(p^n) = 1}
  one_mem' := ⟨0,one_pow _⟩
  mul_mem' := by
    rintro a b ⟨i,u⟩ ⟨j,v⟩
    refine ⟨i+j,?_⟩
    rw [mul_pow,pow_add,pow_mul,u,one_pow,mul_comm (p^i),pow_mul,v,one_pow,one_mul]
  inv_mem' := by
    rintro a ⟨i,u⟩
    exact ⟨i,by rw [inv_pow,u,inv_one]⟩

abbrev Rot (p : ℕ) := ↥(rootsGroup p)
variable {p : ℕ}

def rootVal (p : ℕ) : Rot p →* K :=
  (Units.coeHom K).comp (rootsGroup p).subtype

theorem rootsPeriodic (hp : p.Prime) : periodicAction (Rot p) := by
  intro g
  obtain ⟨n,e⟩ := g.property
  exact ⟨p^n,pow_pos hp.pos _,Subtype.ext e⟩

theorem extractPrimePower (hp : p.Prime) (g : Rot p) (e : ℕ) : ∃ t : Rot p, t^(p^e) = g := by
  let : IsAlgClosed K := (IsAlgClosed.algebraicClosure_eq_bot_iff K ℂ).mp
    (algebraicClosure.algebraicClosure_eq_bot ℚ ℂ)
  obtain ⟨v,hv⟩ := IsAlgClosed.exists_pow_nat_eq (rootVal p g) (pow_pos hp.pos e)
  have vn : v ≠ 0 := by
    intro z
    have nz : rootVal p g ≠ 0 := g.val.ne_zero
    rw [z,zero_pow (pow_pos hp.pos e).ne'] at hv
    exact nz hv.symm
  let w := Units.mk0 v vn
  have eq : w^(p^e) = g.val := Units.ext (by rw [Units.val_pow_eq_pow_val]; exact hv)
  obtain ⟨n,hg⟩ := g.property
  have mem : w ∈ rootsGroup p := ⟨e+n,by rw [pow_add,pow_mul,eq,hg]⟩
  exact ⟨⟨w,mem⟩,Subtype.ext eq⟩

theorem rootsDivisible (hp : p.Prime) : divisiblePowers (Rot p) := by
  intro n hn g
  obtain ⟨e,m,nd,rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn.ne' p hp.ne_one
  obtain ⟨v,ev⟩ := extractPrimePower hp g e
  obtain ⟨j,hj⟩ := v.property
  have order : v^(p^j) = 1 := Subtype.ext hj
  obtain ⟨a,b,eq⟩ := ((hp.coprime_iff_not_dvd.mpr nd).symm.pow_right j).isCoprime
  refine ⟨v^a,?_⟩
  rw [mul_comm (p^e),pow_mul]
  suffices (v^a)^m = v by rw [this,ev]
  have z := congrArg (fun i : ℤ => v^i) eq
  change v^(a*(m:ℤ)+b*((p^j:ℕ):ℤ)) = v^(1:ℤ) at z
  rw [zpow_add,zpow_mul,mul_comm b,zpow_mul,zpow_natCast,zpow_natCast,order,
    one_zpow,mul_one,zpow_one] at z
  exact z
end ArticleI
