import Core.Cycle175
noncomputable section
namespace II177
open Polynomial II175 II106
variable (k : Type) [Field k]
def fa (c : ℕ) := (1-X)*(∑ j ∈ Finset.range c, (X:k[X])^j)^2
def fd (c : ℕ) := X*(∑ j ∈ Finset.range c, (X:k[X])^j)^2

variable [CharP k 3] {c d m n : ℕ}

private theorem sigmaOne (cop : c.Coprime 6) :
    eval 1 (∑ j ∈ Finset.range c, (X:k[X])^j) ≠ 0 := by
  have h : ¬ 3 ∣ c := Nat.prime_three.coprime_iff_not_dvd.mp
    (Nat.Coprime.of_dvd_right (by decide : 3 ∣ 6) cop).symm
  simpa [eval_geom_sum] using (show (c:k) ≠ 0 from fun e => h ((CharP.cast_eq_zero_iff k 3 c).mp e))

theorem fa_ne (cop : c.Coprime 6) : fa k c ≠ 0 := by
  apply mul_ne_zero
  · intro h
    simpa using congrArg (eval (0:k)) h
  · exact pow_ne_zero _ (fun h => sigmaOne k cop (by rw [h, eval_zero]))

theorem fd_ne (cop : c.Coprime 6) : fd k c ≠ 0 :=
  mul_ne_zero X_ne_zero (pow_ne_zero _ (fun h => sigmaOne k cop (by rw [h, eval_zero])))

private theorem simple (cop : c.Coprime 6) : rootMultiplicity 1 (fa k c) = 1 := by
  classical
  rw [fa,rootMultiplicity_mul (show (1-X)*(∑ j ∈ Finset.range c, (X:k[X])^j)^2 ≠ 0 from fa_ne k cop)]
  rw [rootMultiplicity_eq_zero (show ¬ IsRoot ((∑ j ∈ Finset.range c, (X:k[X])^j)^2) 1 by
    rw [IsRoot,eval_pow]; exact pow_ne_zero _ (sigmaOne k cop)),add_zero]
  have h : (1-X:k[X]) = (-1)*(X-C 1) := by simp
  rw [h,rootMultiplicity_mul (by
    rw [← h]
    intro e
    simpa using congrArg (eval (0:k)) e),rootMultiplicity_X_sub_C,
    rootMultiplicity_eq_zero (show ¬ IsRoot (-1:k[X]) 1 by simp [IsRoot])]
  simp

omit [CharP k 3] in
private theorem fa_root (y : kˣ) : eval (y:k) (fa k c) = 0 ↔ y^c = 1 := by
  have e : y^c = 1 ↔ (y:k)^c = 1 := by rw [← Units.val_pow_eq_pow_val,Units.val_eq_one]
  rw [e]
  by_cases h : (y:k) = 1
  · simp [fa,h]
  · simp [fa,eval_geom_sum,geom_sum_eq h,sub_eq_zero,Ne.symm h,h]

theorem familyH2 (cop : c.Coprime 6) : H2 3 2 (fa k c) (fd k c) := by
  have free : Free 2 (fa k c) 1 := by
    refine ⟨⟨1,by decide,one_pow _⟩,by simp [fa],?_⟩
    intro y hy he
    have hc : Nat.Coprime 2 c := (Nat.Coprime.of_dvd_right (by decide : 2 ∣ 6) cop).symm
    have cp : 0 < c := Nat.pos_of_ne_zero (by rintro rfl; norm_num [Nat.Coprime] at cop)
    apply hy.1
    exact ⟨_,Nat.totient_pos.mpr cp,(pow_eq_pow_of_modEq (Nat.ModEq.pow_totient hc)
      ((fa_root k y).mp he)).trans (pow_one _)⟩
  refine ⟨⟨1,free,?_⟩,1,free,?_⟩
  · simp [simple k cop]
  · rw [Units.val_one,simple k cop,rootMultiplicity_eq_zero (show ¬ IsRoot (fd k c) 1 by
      simp only [IsRoot,fd,eval_mul,eval_X,one_mul,eval_pow]
      exact pow_ne_zero _ (sigmaOne k cop))]
    decide

private theorem multiple (cop : c.Coprime 6) (y : kˣ) (hy : y^c = 1) (hne : y ≠ 1) :
    2 ≤ rootMultiplicity (y:k) (fa k c) := by
  let S := ∑ j ∈ Finset.range c, (X:k[X])^j
  have hn : S ≠ 0 := fun h => sigmaOne k cop (by change eval 1 S = 0; rw [h, eval_zero])
  have hs : IsRoot S (y:k) := by
    have e := (fa_root k y).mpr hy
    change eval (y:k) ((1-X)*S^2) = 0 at e
    rw [eval_mul,eval_sub,eval_one,eval_X,eval_pow] at e
    have he : 1 - (y:k) ≠ 0 := sub_ne_zero.mpr (Ne.symm (fun h => hne (Units.ext h)))
    exact (sq_eq_zero_iff.mp ((mul_eq_zero.mp e).resolve_left he))
  have p := (rootMultiplicity_pos hn).mpr hs
  change 2 ≤ rootMultiplicity _ ((1-X)*S^2)
  rw [rootMultiplicity_mul (show (1-X)*S^2 ≠ 0 from fa_ne k cop),sq,
    rootMultiplicity_mul (mul_ne_zero hn hn)]
  omega

variable [IsAlgClosed k]
local instance : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

private theorem greatestFa (pos : 0 < c) (cop : c.Coprime 6) : Greatest 2 (fa k c) c := by
  obtain ⟨x,hx,e,o⟩ := periodicLift (l:=3) (q:=2) (m:=c) (by decide)
    (show Periodic 2 (1:kˣ) from ⟨1,by decide,one_pow _⟩) ⟨pos,cop⟩
  exact ⟨x,hx,(fa_root k x).mpr e,by simpa using o,
    fun y _ hy => Nat.le_of_dvd pos (orderOf_dvd_iff_pow_eq_one.mpr ((fa_root k y).mp hy))⟩

private theorem siteDvd (cop : c.Coprime 6) (cop' : d.Coprime 6) (hm : valid 3 2 m)
    (eq : m*c = n*d)
    (same : ∀ (x : kˣ) t, Period 2 x t → cyc 2 (fa k c) m x t = cyc 2 (fa k d) n x t) :
    m ∣ n := by
  obtain ⟨x,⟨t,ht⟩,e,o⟩ := periodicLift (q:=2) (by decide)
    (show Periodic 2 (1:kˣ) from ⟨1,by decide,one_pow _⟩) hm
  rw [orderOf_one,mul_one] at o
  have pm (j : ℕ) : (x^(2^j))^m = 1 := by rw [← pow_mul,mul_comm,pow_mul,e,one_pow]
  by_contra h
  have lt : cyc 2 (fa k c) m x t < cyc 2 (fa k d) n x t := by
    apply Finset.sum_lt_sum_of_nonempty ⟨0,Finset.mem_range.mpr ht.1⟩
    intro j _
    have cp := (cycleOrder (by decide : 2 ≤ 2) (show Periodic 2 x from ⟨t,ht⟩)).2
    have ne : (x^(2^j))^n ≠ 1 := by
      intro a
      apply h
      rw [← o]
      exact ((IsPrimitiveRoot.orderOf x).pow_of_coprime _ (cp.pow_left j)).dvd_of_pow_eq_one n a
    have pd : ((x^(2^j))^n)^d = 1 := by rw [← pow_mul,← eq,pow_mul,pm,one_pow]
    rw [pm,Units.val_one,simple k cop]
    exact_mod_cast (show 1 < _ from multiple k cop' _ pd ne)
  exact lt.ne (same x t ht)

theorem familyH1 {I : Type} (c : I → ℕ) (inj : Function.Injective c)
    (pos : ∀ i, 0 < c i) (cop : ∀ i, Nat.Coprime (c i) 6) :
    H1 3 2 (fun i => fa k (c i)) := by
  have gt := fun i => greatestFa k (pos i) (cop i)
  have one (i : I) (m : ℕ) : cyc 2 (fa k (c i)) m 1 1 = 1 := by
    simp [cyc,simple k (cop i)]
  constructor
  · intro i m _
    exact ⟨1,1,⟨by decide,one_pow _⟩,by rw [one]; decide⟩
  intro i m j n hm hn ne r
  by_contra! h
  have er := h 1 1 ⟨by decide,one_pow _⟩
  rw [one,one,mul_one] at er
  subst r
  simp only [one_mul] at h
  obtain ⟨x,t,hx,nx,ox⟩ := attain (by decide : 2 ≤ 2) (gt i) hm
  obtain ⟨y,p,hy,ny,oy⟩ := attain (by decide : 2 ≤ 2) (gt j) hn
  have e : m*c i = n*c j := by
    apply le_antisymm
    · rw [← ox]
      exact upper (by decide) (gt j) hn.1 hx (by rwa [← h x t hx])
    · rw [← oy]
      exact upper (by decide) (gt i) hm.1 hy (by rwa [h y p hy])
  have mn := Nat.dvd_antisymm (siteDvd k (cop i) (cop j) hm e h)
    (siteDvd k (cop j) (cop i) hn e.symm (fun z s hz => (h z s hz).symm))
  subst n
  exact ne (by rw [inj (Nat.eq_of_mul_eq_mul_left hm.1 e)])

end II177
