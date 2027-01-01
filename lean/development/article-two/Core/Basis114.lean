import Core.Reduce113
noncomputable section
namespace II114
open NumberField Finset Module
open scoped NumberField Classical
variable (E : Type) [Field E] [NumberField E]
abbrev Idx := Free.ChooseBasisIndex ℤ (𝓞 E)
theorem cardinal : Fintype.card (Idx E) = finrank ℚ E := by
  rw [← RingOfIntegers.rank,finrank_eq_card_basis (RingOfIntegers.basis E)]
def coord := (RingOfIntegers.basis E).equivFun

theorem upper : ∃ c : ℝ, 1 ≤ c ∧ ∀ x : 𝓞 E, ∀ i, |((coord E x i:ℤ):ℝ)| ≤ c*house (x:E) := by
  have h := NumberField.house.basis_repr_norm_le_const_mul_house E
  simp only [Basis.repr_reindex, Finsupp.equivMapDomain_apply, Equiv.symm_symm,
        integralBasis_repr_apply, algebraMap_int_eq, eq_intCast, Rat.cast_intCast,
        Complex.norm_intCast] at h
  have h' : ∃ c : ℝ, ∀ x : 𝓞 E, ∀ i, |((coord E x i:ℤ):ℝ)| ≤ c*house (x:E) := by
    have aux (c : ℝ) (b : ∀ x : 𝓞 E, ∀ j : E →+* ℂ, |(((RingOfIntegers.basis E).repr x ((equivReindex E) j):ℤ):ℝ)| ≤ c*house (x:E)) :
        ∀ x : 𝓞 E, ∀ i, |((coord E x i:ℤ):ℝ)| ≤ c*house (x:E) := by
      intro x i
      have t := b x ((equivReindex E).symm i)
      simp only [Equiv.apply_symm_apply] at t
      exact t
    exact ⟨_,aux _ h⟩
  obtain ⟨c,hc⟩ := h'
  exact ⟨max 1 c,le_max_left _ _,fun x i => (hc x i).trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (house_nonneg _))⟩

def digit {N : ℕ} (u : Idx E → Fin (N+1)) : 𝓞 E :=
  (coord E).symm (fun i => (u i).val)

theorem digit_inj {N : ℕ} : Function.Injective (digit E (N:=N)) := by
  intro u v e
  have h := (coord E).symm.injective e
  exact funext fun i => Fin.ext (by exact_mod_cast congrFun h i)

theorem lower : ∃ c : ℝ, 1 ≤ c ∧ ∀ N : ℕ, ∀ u : Idx E → Fin (N+1),
    ∀ τ : E →+* ℂ, ‖τ (digit E u:E)‖ ≤ c*N := by
  let B := RingOfIntegers.basis E
  refine ⟨1+∑ i, house (B i:E),le_add_of_nonneg_right
    (sum_nonneg fun _ _ => house_nonneg _),fun N u τ => ?_⟩
  unfold digit coord
  rw [Basis.equivFun_symm_apply]
  change ‖τ ((algebraMap (𝓞 E) E) _)‖ ≤ _
  rw [map_sum,map_sum]
  refine (norm_sum_le _ _).trans ?_
  rw [add_mul,one_mul,Finset.sum_mul]
  refine le_add_of_nonneg_of_le (by positivity) (sum_le_sum ?_)
  intro i _
  rw [zsmul_eq_mul,map_mul,map_mul,map_intCast,map_intCast,norm_mul,Complex.norm_intCast,
    Int.cast_natCast,abs_of_nonneg (Nat.cast_nonneg _),mul_comm]
  exact mul_le_mul (norm_embedding_le_house _ _) (by exact_mod_cast Nat.le_of_lt_succ (u i).isLt)
    (by positivity) (house_nonneg _)
theorem collision {X Y : Type} [Fintype X] [Fintype Y] (f : X → Y → 𝓞 E)
    (N : ℕ) (b : ∀ x y i, |((coord E (f x y) i:ℤ):ℝ)| ≤ N)
    (c : (2*N+1)^(finrank ℚ E * Fintype.card Y) < Fintype.card X) :
    ∃ x x', x ≠ x' ∧ f x = f x' := by
  let code : X → Y → Idx E → Fin (2*N+1) := fun x y i =>
    ⟨(coord E (f x y) i + N).toNat, by
      have h : |coord E (f x y) i| ≤ (N:ℤ) := by exact_mod_cast b x y i
      rw [abs_le] at h
      omega⟩
  have l : Fintype.card (Y → Idx E → Fin (2*N+1)) < Fintype.card X := by
    simpa only [Fintype.card_fun,Fintype.card_fin,cardinal,← pow_mul] using c
  obtain ⟨x,x',ne,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt code l
  refine ⟨x,x',ne,funext fun y => (coord E).injective (funext fun i => ?_)⟩
  have h : |coord E (f x y) i| ≤ (N:ℤ) := by exact_mod_cast b x y i
  have g : |coord E (f x' y) i| ≤ (N:ℤ) := by exact_mod_cast b x' y i
  have e : (coord E (f x y) i + N).toNat = (coord E (f x' y) i + N).toNat :=
    congrArg Fin.val (congrFun (congrFun eq y) i)
  rw [abs_le] at h g
  omega
theorem rectLoss (u t A : ℕ) (hu : 1 ≤ u) (ha : 1 ≤ A) :
    let D := A*(t+1)*u
    A * (D^t - (D-u)^t) ≤ D^t := by
  intro D
  have hud : u ≤ D := Nat.le_mul_of_pos_left u (by positivity)
  have dp : (0:ℝ) < D := by exact_mod_cast (show 0 < D by omega)
  have l : (u:ℝ) ≤ D := by exact_mod_cast hud
  have z : -2 ≤ -((u:ℝ)/D) := by
    have := (div_le_one dp).mpr l
    linarith
  have b' : 1 + (t:ℝ)* -((u:ℝ)/D) ≤ ((D-u:ℝ)/D)^t := by
    rw [sub_div,div_self dp.ne',sub_eq_add_neg]
    exact one_add_mul_le_pow z t
  have a : (A:ℝ)*t*u ≤ D := by
    exact_mod_cast (show A*t*u ≤ D from Nat.mul_le_mul_right u (Nat.mul_le_mul_left A (by omega)))
  have l' : 1 - (1:ℝ)/A ≤ 1 + (t:ℝ)* -((u:ℝ)/D) := by
    have ap : (0:ℝ) < A := by exact_mod_cast ha
    field_simp
    linarith
  have c := l'.trans b'
  rw [div_pow] at c
  have ap : (0:ℝ) < A := by exact_mod_cast ha
  have e : (A:ℝ) * ((D:ℝ)^t - (D-u:ℝ)^t) ≤ (D:ℝ)^t := by
    field_simp at c
    linarith
  have y : (D-u)^t ≤ D^t := Nat.pow_le_pow_left (by omega) _
  exact_mod_cast (show (A:ℝ)*((D^t - (D-u)^t:ℕ):ℝ) ≤ (D^t:ℕ) by
    rw [Nat.cast_sub y,Nat.cast_pow,Nat.cast_pow,Nat.cast_sub hud];exact e)
open Real
abbrev Inputs (Y B : Type) (n P V : ℕ) :=
  (Y → Fin n → Fin (P+1)) × (B → Idx E → Fin (V+1))

theorem count {Y B : Type} [Fintype Y] [Fintype B] [Nonempty Y]
    (n P V N A : ℕ) (H C ρ ε : ℝ)
    (loss : A*(Fintype.card Y - Fintype.card B) ≤ Fintype.card Y)
    (hp : ρ*H ≤ n*log (P+1:ℝ)) (hv : C*H ≤ log (V+1:ℝ))
    (hn : log (2*N+1:ℝ) ≤ (C+ε)*H)
    (ha : 0 < A) (hh : 0 < H) (hc : 0 ≤ C)
    (room : (finrank ℚ E:ℝ)*C < A*(ρ-(finrank ℚ E:ℝ)*ε)) :
    (2*N+1)^(finrank ℚ E * Fintype.card Y) < Fintype.card (Inputs E Y B n P V) := by
  let e : ℝ := finrank ℚ E
  let y : ℝ := Fintype.card Y
  let b : ℝ := Fintype.card B
  have ep : 0 ≤ e := by unfold e;positivity
  have yp : 0 < y := by unfold y;exact_mod_cast Fintype.card_pos
  have bp : 0 ≤ b := by unfold b;positivity
  have ap : (0:ℝ) < A := by exact_mod_cast ha
  have l : (A:ℝ)*(y-b) ≤ y := by
    have m : A*Fintype.card Y ≤ Fintype.card Y + A*Fintype.card B := by
      rw [← Nat.sub_le_iff_le_add,← Nat.mul_sub];exact loss
    rw [mul_sub,sub_le_iff_le_add]; unfold y b; exact_mod_cast m
  have r : e*C*(y-b) < (ρ-e*ε)*y := by
    apply lt_of_mul_lt_mul_left _ ap.le
    have u := mul_le_mul_of_nonneg_left l (mul_nonneg ep hc)
    change e*C < (A:ℝ)*(ρ-e*ε) at room
    linarith [mul_lt_mul_of_pos_right room yp]
  have z : e*y*log (2*N+1:ℝ) < y*(n*log (P+1:ℝ)) + e*b*log (V+1:ℝ) := by
    linarith [mul_lt_mul_of_pos_right r hh,
      mul_le_mul_of_nonneg_left hp yp.le,mul_le_mul_of_nonneg_left hv (mul_nonneg ep bp),
      mul_le_mul_of_nonneg_left hn (mul_nonneg ep yp.le)]
  simp only [Inputs,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,cardinal]
  have eq : ((2*N+1:ℝ)^(finrank ℚ E * Fintype.card Y)) <
      ((P+1:ℝ)^n)^Fintype.card Y * ((V+1:ℝ)^finrank ℚ E)^Fintype.card B := by
    rw [← log_lt_log_iff (by positivity) (by positivity),log_mul (by positivity) (by positivity)]
    simp only [log_pow,Nat.cast_mul]
    unfold e y b at z
    linarith
  exact_mod_cast eq
