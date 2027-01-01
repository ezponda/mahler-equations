import Core.Scalar
noncomputable section
namespace II108
open PowerSeries Finset
open scoped Classical
variable {E : Type} [Field E] [NumberField E] {U : Set (PowerSeries E)}
    {f g : PowerSeries E}
def fast (U : Set (PowerSeries E)) (f : PowerSeries E) :=
  ∃ M D : ℕ, 1 ≤ M ∧ 1 ≤ D ∧ ∀ k A b : ℕ, M ≤ A →
    (∀ g ∈ U, box k (A^(k+1)) b g) → box (k+1) (M * A^(k+1)) (D*b) f

theorem fixedBox.fastAt (h : fixedBox f) : fast U f := by
  obtain ⟨M,D,hm,hd,h⟩ := h
  refine ⟨M,D,hm,hd,fun k A b le _ n hn => ?_⟩
  apply (h _ _ hn).mono _ (dvd_mul_right D b)
  rw [pow_succ M (k+1),mul_comm]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left le _)

theorem fast.zero : fast U 0 :=
  ⟨1,1,le_rfl,le_rfl,fun _ _ _ _ _ _ _ => by rw [map_zero];exact bounded.zero⟩

theorem fast.add (h : fast U f) (j : fast U g) : fast U (f+g) := by
  obtain ⟨M,D,hm,hd,hf⟩ := h
  obtain ⟨N,B,hn,hb,hg⟩ := j
  refine ⟨M+N,D*B,by omega,one_le_mul_of_one_le_of_one_le hd hb,fun k A b le p n lt => ?_⟩
  have x := hf k A b (by omega) p n lt
  have y := hg k A b (by omega) p n lt
  rw [map_add,add_mul]
  constructor
  · exact (x.add y).1
  · rw [mul_add]
    exact (x.mono le_rfl (mul_dvd_mul (dvd_mul_right D B) (dvd_refl b))).2.add
      (y.mono le_rfl (mul_dvd_mul (dvd_mul_left B D) (dvd_refl b))).2

theorem fast.sum {J : Type} (s : Finset J) (a : J → PowerSeries E)
    (h : ∀ i ∈ s, fast U (a i)) : fast U (∑ i ∈ s, a i) := by
  induction s using Finset.induction_on with
  | empty => rw [sum_empty];exact fast.zero
  | insert i s hi ih =>
    rw [sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj => h j (by simp [hj]))

theorem fast.poly (h : fast U f) (p : Polynomial E) : fast U (p.toPowerSeries * f) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [Polynomial.coe_add,add_mul]; exact hp.add hq
  | monomial n c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial,Polynomial.coe_mul,Polynomial.coe_C,
      Polynomial.coe_pow,Polynomial.coe_X,mul_assoc]
    obtain ⟨M,D,hm,hd,hf⟩ := h
    obtain ⟨N,B,hn,hb,hc⟩ := scalar c
    refine ⟨N*M,B*D,one_le_mul_of_one_le_of_one_le hn hm,one_le_mul_of_one_le_of_one_le hb hd,
      fun k A b le pr m lt => ?_⟩
    rw [coeff_C_mul,coeff_X_pow_mul',mul_assoc N,mul_assoc B]
    apply hc.mul
    split
    · exact hf k A b ((Nat.le_mul_of_pos_left _ hn).trans le) pr _ (by omega)
    · exact bounded.zero

theorem fast.shift (hf : f ∈ U) (d : ℕ) (hd : 1 < d) : fast U (expand d (by omega) f) := by
  refine ⟨1,1,le_rfl,le_rfl,fun k A b _ pr n lt => ?_⟩
  rw [coeff_expand,one_mul,one_mul]
  split
  · apply pr _ hf
    rw [Nat.div_lt_iff_lt_mul (by omega)]
    rw [pow_succ] at lt
    exact lt.trans_le (Nat.mul_le_mul_left _ hd)
  · exact bounded.zero

theorem common {J : Type} (s : Finset J) (P : J → ℕ → ℕ → Prop)
    (h : ∀ i ∈ s, ∃ M D, 1 ≤ M ∧ 1 ≤ D ∧ P i M D) :
    ∃ A B, 1 ≤ A ∧ 1 ≤ B ∧ ∀ i ∈ s, ∃ M D, M ≤ A ∧ D ∣ B ∧ P i M D := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1,1,le_rfl,le_rfl,by simp⟩
  | insert i s hi ih =>
    obtain ⟨A,B,ha,hb,hp⟩ := ih (fun j hj => h j (by simp [hj]))
    obtain ⟨M,D,hm,hd,he⟩ := h i (by simp)
    refine ⟨max M A,D*B,by omega,one_le_mul_of_one_le_of_one_le hd hb,?_⟩
    intro j hj
    rcases mem_insert.mp hj with rfl|hs
    · exact ⟨_,_,le_max_left _ _,dvd_mul_right _ _,he⟩
    obtain ⟨m,d,hl,hv,hq⟩ := hp j hs
    exact ⟨_,_,hl.trans (le_max_right _ _),hv.trans (dvd_mul_left _ _),hq⟩

def grows (f : PowerSeries E) := ∃ A B : ℕ, 1 ≤ A ∧ 1 ≤ B ∧
  ∀ k, box k (A^(k+1)) (B^(k+1)) f

theorem closeBox (fin : U.Finite) (h0 : ∀ g ∈ U, coeff 0 g = 0)
    (h : ∀ g ∈ U, fast U g) (hf : f ∈ U) : grows f := by
  obtain ⟨A,B,ha,hb,hh⟩ := common fin.toFinset
    (fun g M D => ∀ k a b : ℕ, M ≤ a →
       (∀ u ∈ U, box k (a^(k+1)) b u) → box (k+1) (M*a^(k+1)) (D*b) g)
    (fun g hg => h g (fin.mem_toFinset.mp hg))
  have all (k : ℕ) : ∀ g ∈ U, box k (A^(k+1)) (B^(k+1)) g := by
    induction k with
    | zero =>
      intro g hg n hn
      rw [pow_zero] at hn
      rw [show n = 0 by omega,h0 _ hg]
      exact bounded.zero
    | succ k ih =>
      intro g hg n hn
      obtain ⟨M,D,le,dv,hs⟩ := hh _ (fin.mem_toFinset.mpr hg)
      apply (hs k A _ le ih n hn).mono
      · rw [pow_succ' A (k+1)]
        exact Nat.mul_le_mul_right _ le
      · rw [pow_succ' B (k+1)]
        exact mul_dvd_mul dv dvd_rfl
  exact ⟨A,B,ha,hb,fun k => all k f hf⟩
