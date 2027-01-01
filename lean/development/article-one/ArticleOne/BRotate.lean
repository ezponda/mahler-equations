import ArticleOne.BRestrict
noncomputable section
namespace I6B
open ArticleI
variable {S : Alphabet} {M b D L t : ℕ} {e : S → ℕ}

theorem smaller (hs : Bases S) (norm : Normal S M e) (g : S) (r : ℕ) :
    Bases (S.erase g.val) ∧
    Normal (S.erase g.val) (M*g.val^r) (fun i => e ⟨i.val,(Finset.mem_erase.mp i.property).2⟩) := by
  let f : ↥(S.erase g.val) → S := fun i => ⟨i.val,(Finset.mem_erase.mp i.property).2⟩
  refine ⟨⟨fun i => hs.gt (f i),?_⟩,?_⟩
  · intro i j h
    exact hs.cop (show f i ≠ f j from fun eq => h (Subtype.ext (congrArg (fun x : S => x.val) eq)))
  intro i
  obtain ⟨N,E,C⟩ := norm (f i)
  have ne : f i ≠ g := fun eq => (Finset.mem_erase.mp i.property).1 (congrArg Subtype.val eq)
  exact ⟨N*g.val^r,by rw [E,mul_assoc],C.mul_right ((hs.cop ne).pow_right _)⟩

def phase (z : K) (j n : ℕ) := z^(j*n) - 1

theorem phase_eq {z : K} (j : ℕ) {n m q : ℕ} (p : z^q = 1) (E : n ≡ m [MOD q]) :
    phase z j n = phase z j m := by
  have H (x : ℕ) : z^(j*x) = z^(j*(x%q)) := by
    conv => lhs; rw [← Nat.mod_add_div x q]
    rw [Nat.mul_add,pow_add,← Nat.mul_assoc,Nat.mul_comm j q,Nat.mul_assoc,pow_mul z q,p,one_pow,mul_one]
  rw [phase,phase,H n,H m,show n%q = m%q from E]

theorem rotate_less (a : Weight S M b D) (hs : Bases S) (g : S)
    (hl : 0 < L) (dm : M ∣ L) (dg : g.val^t ∣ L)
    {z : K} (p : z^(g.val^t) = 1) (j : ℕ) :
    ∃ a' : Weight (S.erase g.val) L b D, ∀ n, a'.seq n = phase z j n * a.seq n := by
  let T := S.erase g.val
  let A := a.refineMod hl
  let u := fun c : Fin L => (ν (c.val+L) : S → ℕ)
  let w := fun c : Fin L => phase z j c.val
  refine ⟨A.restrictTo T u w,?_⟩
  intro n
  by_cases hn : n = 0
  · simp [hn,Weight.seq]
  have pos := Nat.pos_of_ne_zero hn
  let c : Fin L := ⟨n%L,Nat.mod_lt _ hl⟩
  have eq : n ≡ c.val [MOD L] := (Nat.mod_modEq _ _).symm
  have W : w c = phase z j n := phase_eq j p (eq.symm.of_dvd dg)
  rw [Weight.at_pos _ pos,Weight.restrict_read]
  change w c * A.read n (joinVars (u c) (ν n : T → ℕ)) = _
  rw [W]
  by_cases d : g.val^t ∣ n
  · have Z := phase_eq j p (Nat.modEq_zero_iff_dvd.mpr d)
    rw [Z]
    simp [phase]
  have low := lt_of_not_ge (fun h => d
    ((padicValNat_dvd_iff_le_of_ne_one (hs.gt g).ne' hn).mpr h))
  have V : joinVars (u c) (ν n : T → ℕ) = (ν n : S → ℕ) := by
    funext i
    by_cases h : i = g
    · subst i
      unfold joinVars
      rw [dite_eq_right (show g.val ∉ T by simp [T])]
      exact (frozen (hs.gt g) pos (Nat.add_pos_right _ hl)
        ((eq.trans Nat.add_modEq_right.symm).of_dvd dg) low).symm
    rw [joinVars,dite_eq_left (Finset.mem_erase.mpr
      ⟨show i.val ≠ g.val from fun x => h (Subtype.ext x),i.property⟩)]
    rfl
  rw [V,← A.at_pos pos,show A.seq = a.seq from a.refine_seq hl dm]

theorem rotate_period (a : Weight S M b D) (hs : Bases S) (g : S) (dep : Depends a g)
    (dm : M ∣ L) (dg : g.val^t ∣ L) {z : K} (p : z^(g.val^t) = 1) (j : ℕ) :
    HasPeriod L (fun n => phase z j n * a.seq n) := by
  intro n m hn hm eq
  have E := eq.of_dvd dg
  dsimp only
  rw [← phase_eq j p E]
  by_cases d : g.val^t ∣ n
  · rw [phase_eq j p (Nat.modEq_zero_iff_dvd.mpr d)]
    simp [phase]
  rw [dep n m hn hm (eq.of_dvd dm) (frozen (hs.gt g) hn hm E
    (lt_of_not_ge (fun h => d ((padicValNat_dvd_iff_le_of_ne_one (hs.gt g).ne' hn.ne').mpr h))))]
end I6B
