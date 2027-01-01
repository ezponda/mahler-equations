import Core.NoDep169

/-!
# From level zero to all levels (Article II, Lemmas `mixed:reduction` and `mixed:gluing`)

`graded_generic` is the part of Lemma 5.9 that excludes a last variable of positive level,
stated for any equivariant family of coordinates. `G` is a commutative group (the points of
a product of Witt groups over `Ω`), `F` the additive operator `y ↦ L(σ y)`, and `Z g k`
the value of the coordinate `k` at the translate `X +_W g` of the actual tuple. The keys have a
rank `rk`; rank `0` is Witt level zero. `polyIn ι Z S` is the ring of functions of the point `g`
that are polynomials over `Ω` in the coordinates of `S`. If every coordinate moves triangularly
under translations and under the operator, the level-zero projections of the kernels of the
iterates of `F` are dense, pure translations in one positive coordinate lift through `F`, and a
subgroup dense at level zero is dense, then independence of the coordinates of level zero implies
independence of all. The inductive step is the stable `II169.independent`, which is stated in this
generality. No condition (K1)-(K3) enters.
-/

set_option autoImplicit false

noncomputable section
namespace CandidateII.Mixed

open MvPolynomial II168

variable {Ω E : Type} [Field Ω] [Field E]

/-- Independence passes to a subfamily. -/
theorem inj_of_comp {A B : Type} (ι : Ω →+* E) (f : A → B) (hf : Function.Injective f)
    (x : B → E) (y : A → E) (h : ∀ a, x (f a) = y a)
    (H : Function.Injective (eval₂Hom ι x)) : Function.Injective (eval₂Hom ι y) := by
  have e : eval₂Hom ι y = (eval₂Hom ι x).comp (rename f).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp
    · intro i
      simp [h]
  rw [e]
  exact H.comp (rename_injective f hf)

/-- Independence is tested on initial segments. -/
theorem inj_of_segments {Key : Type} [LinearOrder Key] (ι : Ω →+* E) (S : Set Key) (x : Key → E)
    (H : ∀ k ∈ S, Function.Injective (eval₂Hom ι (fun i : Set.Iic k => x i))) :
    Function.Injective (eval₂Hom ι (fun i : S => x i)) := by
  classical
  rw [injective_iff_map_eq_zero]
  intro P hP
  obtain ⟨s, Q, rfl⟩ := exists_finset_rename P
  have hQ : eval₂Hom ι (fun i : {i // i ∈ s} => x i.val) Q = 0 := by
    rw [← hP]
    rw [eval₂Hom_rename]
    rfl
  suffices Q = 0 by rw [this, map_zero]
  rcases s.eq_empty_or_nonempty with rfl | hs
  · have : IsEmpty {i // i ∈ (∅ : Finset S)} := ⟨fun i => absurd i.2 (Finset.notMem_empty _)⟩
    rw [eq_C_of_isEmpty Q, eval₂Hom_C] at hQ
    rw [eq_C_of_isEmpty Q, ι.injective (hQ.trans ι.map_zero.symm), map_zero]
  · let k := s.max' hs
    have hi := inj_of_comp ι
      (fun i : {i // i ∈ s} => (⟨i.val.val, s.le_max' i.val i.2⟩ : Set.Iic k.val))
      (fun i j h => Subtype.ext (Subtype.ext (congrArg (fun z : Set.Iic k.val => z.val) h)))
      (fun i : Set.Iic k.val => x i) (fun i => x i.val) (fun _ => rfl) (H k.val k.2)
    exact hi (hQ.trans (map_zero _).symm)

/-- The functions of the point that are polynomials over `Ω` in the coordinates of `S`. -/
def polyIn {G Key : Type} (ι : Ω →+* E) (Z : G → Key → E) (S : Set Key) : Subring (G → E) :=
  (RingHom.pi fun g => eval₂Hom ι (fun i : S => Z g i) :
    MvPolynomial S Ω →+* (G → E)).range

section PolyIn
variable {G Key : Type} {ι : Ω →+* E} {Z : G → Key → E} {S T : Set Key}

theorem mem_polyIn {f : G → E} :
    f ∈ polyIn ι Z S ↔ ∃ P : MvPolynomial S Ω, ∀ g, eval₂Hom ι (fun i : S => Z g i) P = f g := by
  constructor
  · rintro ⟨P, rfl⟩
    exact ⟨P, fun _ => rfl⟩
  · rintro ⟨P, h⟩
    exact ⟨P, funext h⟩

theorem const_mem_polyIn (a : Ω) : (fun _ => ι a) ∈ polyIn ι Z S :=
  mem_polyIn.mpr ⟨C a, fun _ => eval₂Hom_C _ _ _⟩

theorem coord_mem_polyIn {k : Key} (h : k ∈ S) : (fun g => Z g k) ∈ polyIn ι Z S :=
  mem_polyIn.mpr ⟨X ⟨k, h⟩, fun _ => eval₂Hom_X' _ _ _⟩

theorem polyIn_mono (h : S ⊆ T) : polyIn ι Z S ≤ polyIn ι Z T := by
  intro f hf
  obtain ⟨P, hP⟩ := mem_polyIn.mp hf
  refine mem_polyIn.mpr ⟨rename (fun i => ⟨i.val, h i.2⟩) P, fun g => ?_⟩
  rw [eval₂Hom_rename, ← hP g]
  rfl

end PolyIn

set_option maxHeartbeats 1000000 in
/-- The inductive step of the scalar genericity, for any equivariant graded family. -/
theorem graded_generic {G Key B : Type} [AddCommGroup G] [Countable Key] [IsAlgClosed Ω]
    {l : ℕ} [hp : Fact l.Prime] [CharP Ω l]
    (ι : Ω →+* E) (σ : Ω ≃+* Ω) (τ : E ≃+* E) (comm : ∀ a, τ (ι a) = ι (σ a))
    (Z : G → Key → E) (F : G →+ G) (rk : Key → ℕ)
    (shift0 : ∀ i, rk i = 0 → ∀ h, (fun x => Z (x + h) i) ∈ polyIn ι Z {i | rk i = 0})
    (motion0 : ∀ i, rk i = 0 → (fun x => τ.symm (Z (F x) i)) ∈ polyIn ι Z {i | rk i = 0})
    (shift : ∀ k, 0 < rk k → ∀ h,
      (fun x => Z (x + h) k - Z x k) ∈ polyIn ι Z {i | rk i < rk k})
    (motion : ∀ k, 0 < rk k → ∃ a b : Ω, b ≠ 0 ∧
      (fun x => τ.symm (Z (F x) k) - ι a * Z x k - ι b * Z x k ^ l) ∈
        polyIn ι Z {i | rk i < rk k})
    (π : G →+ (B → Ω))
    (dense : ∀ P : MvPolynomial B Ω, (∀ n, ∀ x ∈ level F n, eval (π x) P = 0) → P = 0)
    (band : ∀ k, 0 < rk k → ∃ (V : AddSubgroup G) (p : V →+ Ω) (a b : Ω), a ≠ 0 ∧ b ≠ 0 ∧
      (∀ x : V, π x.val = 0) ∧
      (∀ x : V, ∀ y : Ω, a * σ y + b * (σ y) ^ l = p x → ∃ z : V, p z = y ∧ F z.val = x.val) ∧
      ∀ x : V, (∀ i, rk i ≤ rk k → i ≠ k → Z x.val i = Z 0 i) ∧ Z x.val k = Z 0 k + ι (p x))
    (total : ∀ H : AddSubgroup G,
      (∀ P : MvPolynomial B Ω, (∀ x ∈ H, eval (π x) P = 0) → P = 0) →
      ∀ P : MvPolynomial Key Ω, (∀ k ∈ H, eval₂Hom ι (Z k) P = 0) → P = 0)
    (zero : Function.Injective (eval₂Hom ι (fun k : {k | rk k = 0} => Z 0 k))) :
    Function.Injective (eval₂Hom ι (Z 0)) := by
  classical
  obtain ⟨enc, encinj⟩ := exists_injective_nat Key
  let key : Key → ℕ ×ₗ ℕ := fun k => toLex (rk k, enc k)
  have keyinj : Function.Injective key := fun i j h =>
    encinj (congrArg (fun z => (ofLex z).2) h)
  let : LinearOrder Key := LinearOrder.lift' key keyinj
  have : WellFoundedLT Key := ⟨(InvImage.wf key (wellFounded_lt (α := ℕ ×ₗ ℕ))).apply⟩
  have below : ∀ i j : Key, rk i < rk j → i < j := fun i j h =>
    show key i < key j from Prod.Lex.left _ _ h
  have mono : ∀ i j : Key, i ≤ j → rk i ≤ rk j := fun i j h =>
    not_lt.mp fun H => (below j i H).not_ge h
  have seg : ∀ k, Function.Injective (eval₂Hom ι (fun i : Set.Iic k => Z 0 i.val)) := by
    intro k
    induction k using WellFoundedLT.induction with
    | _ k ih =>
    by_cases hk : 0 < rk k
    · have prev := inj_of_segments ι (Set.Iio k) (Z 0) (fun i hi => ih i hi)
      obtain ⟨V, p, a, b, ha, hb, null, lift, pure⟩ := band k hk
      have sub0 : {i | rk i = 0} ⊆ Set.Iio k := fun i hi => below i k (hi.trans_lt hk)
      have subk : {i | rk i < rk k} ⊆ Set.Iio k := fun i hi => below i k hi
      have subi : ∀ i : Set.Iio k, {j | rk j < rk i.val} ⊆ Set.Iio k := fun i j hj =>
        (below j i hj).trans i.2
      have step := II169.independent ι (fun g (i : Set.Iio k) => Z g i) (fun g => Z g k) prev
        (by
          intro h i
          suffices H : (fun x => Z (x + h) i.val) ∈ polyIn ι Z (Set.Iio k) by
            obtain ⟨P, hP⟩ := mem_polyIn.mp H
            exact ⟨P, fun x => (hP x).symm⟩
          rcases Nat.eq_zero_or_pos (rk i.val) with h0 | h0
          · exact polyIn_mono sub0 (shift0 _ h0 h)
          · have h1 := add_mem (polyIn_mono (subi i) (shift _ h0 h)) (coord_mem_polyIn i.2)
            convert h1 using 1
            funext x
            simp)
        (by
          intro h
          obtain ⟨P, hP⟩ := mem_polyIn.mp (polyIn_mono subk (shift k hk h))
          exact ⟨P, fun x => by rw [hP x, add_sub_cancel]⟩)
        F τ σ comm hp.out.one_lt
        (by
          intro i
          suffices H : (fun x => τ.symm (Z (F x) i.val)) ∈ polyIn ι Z (Set.Iio k) by
            obtain ⟨P, hP⟩ := mem_polyIn.mp H
            exact ⟨P, fun x => (hP x).symm⟩
          rcases Nat.eq_zero_or_pos (rk i.val) with h0 | h0
          · exact polyIn_mono sub0 (motion0 _ h0)
          · obtain ⟨a, b, -, h1⟩ := motion _ h0
            have c1 := coord_mem_polyIn (ι := ι) (Z := Z) i.2
            have h2 := add_mem (add_mem (polyIn_mono (subi i) h1)
              (mul_mem (const_mem_polyIn a) c1)) (mul_mem (const_mem_polyIn b) (pow_mem c1 l))
            convert h2 using 1
            funext x
            simp only [Pi.add_apply, Pi.mul_apply, Pi.pow_apply]
            ring)
        (by
          obtain ⟨a, b, hb, h1⟩ := motion k hk
          obtain ⟨P, hP⟩ := mem_polyIn.mp (polyIn_mono subk h1)
          exact ⟨a, b, hb, P, fun x => by rw [hP x]; ring⟩)
        π dense V p null a b ha hb lift
        (fun x => ⟨funext fun i => (pure x).1 i.val (mono _ _ (le_of_lt i.2)) (ne_of_lt i.2),
          (pure x).2⟩)
        (by
          intro H hH P hP
          let e : Option (Set.Iio k) → Key := fun o => o.elim k Subtype.val
          have ei : Function.Injective e := by
            intro o o' h
            cases o with
            | none =>
              cases o' with
              | none => rfl
              | some j => exact absurd h.symm (ne_of_lt j.2)
            | some i =>
              cases o' with
              | none => exact absurd h (ne_of_lt i.2)
              | some j => exact congrArg some (Subtype.ext h)
          apply rename_injective e ei
          rw [map_zero]
          refine total H hH _ fun g hg => ?_
          rw [eval₂Hom_rename, ← hP g hg]
          congr 2
          funext o
          cases o <;> rfl)
      let f : Set.Iic k → Option (Set.Iio k) := fun i =>
        if h : i.val < k then some ⟨i.val, h⟩ else none
      refine inj_of_comp ι f ?_ _ _ ?_ step
      · intro i j h
        by_cases hi : i.val < k <;> by_cases hj : j.val < k
        · simp only [f, dite_eq_left hi, dite_eq_left hj, Option.some.injEq] at h
          exact Subtype.ext (congrArg (fun z : Set.Iio k => z.val) h)
        · simp [f, hi, hj] at h
        · simp [f, hi, hj] at h
        · exact Subtype.ext ((le_antisymm i.2 (not_lt.mp hi)).trans
            (le_antisymm j.2 (not_lt.mp hj)).symm)
      · intro i
        by_cases hi : i.val < k
        · simp only [f, dite_eq_left hi, Option.elim_some]
        · simp only [f, dite_eq_right hi, Option.elim_none]
          rw [le_antisymm i.2 (not_lt.mp hi)]
    · have hk0 : rk k = 0 := Nat.eq_zero_of_not_pos hk
      exact inj_of_comp ι
        (fun i : Set.Iic k => (⟨i.val, Nat.eq_zero_of_le_zero (hk0 ▸ mono i.val k i.2)⟩ :
          {k | rk k = 0}))
        (fun i j h => Subtype.ext (congrArg (fun z : {k | rk k = 0} => z.val) h)) _ _
        (fun _ => rfl) zero
  have := inj_of_segments ι Set.univ (Z 0) (fun k _ => seg k)
  exact inj_of_comp ι (fun k => (⟨k, Set.mem_univ k⟩ : (Set.univ : Set Key)))
    (fun i j h => congrArg (fun z : (Set.univ : Set Key) => z.val) h) _ _ (fun _ => rfl) this

end CandidateII.Mixed
