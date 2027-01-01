import Lattices.Fields
noncomputable section
namespace Lattice
open ShortB
open scoped Classical
variable {E : Type} [Field E] {S : Set ℕ} {a b n : ℕ}

/-- The coefficient table of X[n] times the geometric factors indexed
by I ∩ S. Indices are integers, with every non-smooth slot zero. -/
def frac (E : Type) [Field E] (S I : Set ℕ) (n : ℕ) := weights E (I ∩ S) n

lemma unweight (I : Set ℕ) (d : ℕ) :
    weights E I n d = if n ∣ d ∧ supported I (d/n) then 1 else 0 := by
  simp only [weights,chi,MonoidHom.coe_mk,OneHom.coe_mk]
  split_ifs <;> simp_all

lemma frac_off (I : Set ℕ) (hn : supported S n) (ha : ¬supported S a) :
    frac E S I n a = 0 := by
  rw [frac,unweight,if_neg]
  rintro ⟨d,h⟩
  apply ha
  have g : supported S (a/n) := ⟨h.1,fun p hp pd => (h.2 p hp pd).2⟩
  simpa [Nat.div_mul_cancel d] using (supp_mul S (a/n) n).mpr ⟨g,hn⟩

lemma split_weight (I : Set ℕ) (hn : supported S n)
    (ha : supported S a) (hb : supported Sᶜ b) :
    weights E I n (b*a) = frac E S I n a * chi E (I \ S) b := by
  have cp : n.Coprime b :=
    Nat.coprime_of_dvd fun p hp d e => (hb.2 p hp e) (hn.2 p hp d)
  have eb : chi E I b = chi E (I \ S) b := by
    have e : supported I b ↔ supported (I \ S) b :=
      ⟨fun h => ⟨h.1,fun p hp d => ⟨h.2 p hp d,hb.2 p hp d⟩⟩,
       fun h => ⟨h.1,fun p hp d => (h.2 p hp d).1⟩⟩
    simp [chi,e]
  by_cases d : n ∣ a
  · have ea : supported I (a/n) ↔ supported (I ∩ S) (a/n) :=
      ⟨fun h => ⟨h.1,fun p hp e => ⟨h.2 p hp e,ha.2 p hp (e.trans (Nat.div_dvd_of_dvd d))⟩⟩,
       fun h => ⟨h.1,fun p hp e => (h.2 p hp e).1⟩⟩
    have e : chi E I (a/n) = chi E (I ∩ S) (a/n) := by simp [chi,ea]
    rw [frac,weights,weights,if_pos (dvd_mul_of_dvd_right d b),if_pos d,
      Nat.mul_div_assoc b d,map_mul,eb,e,mul_comm]
  · have h : ¬n ∣ b*a := fun g => d (cp.dvd_of_dvd_mul_left g)
    rw [frac,weights,weights,if_neg h,if_neg d,zero_mul]

lemma split_integer (S : Set ℕ) (d : ℕ) (hd : d ≠ 0) :
    ∃ a b, supported S a ∧ supported Sᶜ b ∧ d = b*a := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    by_cases h : supported S d
    · exact ⟨d,1,h,⟨one_ne_zero,fun p hp e => False.elim (hp.ne_one (Nat.dvd_one.mp e))⟩,one_mul _ |>.symm⟩
    have ex : ∃ p, Nat.Prime p ∧ p ∣ d ∧ p ∉ S := by
      by_contra! no
      exact h ⟨hd,no⟩
    obtain ⟨p,hp,pd,ps⟩ := ex
    have nz : d / p ≠ 0 := by
      intro z
      exact hd ((Nat.mul_div_cancel' pd).symm.trans (by rw [z,mul_zero]))
    obtain ⟨a,b,ha,hb,e⟩ := ih (d/p) (Nat.div_lt_self (Nat.pos_of_ne_zero hd) hp.one_lt) nz
    exact ⟨a,p*b,ha,(supp_mul _ _ _).mpr ⟨(supp_prime hp _).mpr ps,hb⟩,
      by rw [mul_assoc,← e,Nat.mul_div_cancel' pd]⟩

variable {ι κ : Type} [Fintype ι] [Fintype κ]
variable (I : ι → Set ℕ) (n : ι → ℕ)
theorem cancel_iff (c : ι → E) :
    (∑ i, c i • column E (I i) (n i)) = 0 ↔
      ∀ a, ∑ i, c i * weights E (I i) (n i) a = 0 := by
  let w := fun d => ∑ i, c i * weights E (I i) (n i) d
  have h (m : ℕ) : (∑ i, c i • column E (I i) (n i)) m =
      ∑ d ∈ m.divisors, w d := by
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,column,Finset.mul_sum,w]
    exact Finset.sum_comm
  constructor
  · intro z
    apply cancel_divisor w
    · simp [w,unweight,supported]
    · intro m
      rw [← h,z,Pi.zero_apply]
  · intro z
    funext m
    rw [h,Pi.zero_apply]
    exact Finset.sum_eq_zero fun d _ => z d

def block (E : Type) [Field E] (S : Set ℕ) (I : ι → Set ℕ) (n : ι → ℕ)
    (tag : ι → κ) (i : ι) (j : κ) : ℕ → E :=
  if tag i = j then frac E S (I i) (n i) else 0

def Primes (I : Set ℕ) := ∀ p ∈ I, Nat.Prime p

omit [Fintype κ] in
lemma chi_li (U : κ → Set ℕ) (pr : ∀ j, Primes (U j)) (inj : Function.Injective U) :
    LinearIndependent E (fun j => (chi E (U j) : ℕ → E)) := by
  apply (linearIndependent_monoidHom ℕ E).comp (fun j => chi E (U j))
  intro i j h
  apply inj
  ext p
  by_cases hp : p.Prime
  · have eq := DFunLike.congr_fun h p
    change (if supported (U i) p then (1:E) else 0) =
      (if supported (U j) p then (1:E) else 0) at eq
    rw [supp_prime hp,supp_prime hp] at eq
    split_ifs at eq <;> simp_all
  exact iff_of_false (fun a => hp (pr i _ a)) (fun a => hp (pr j _ a))

theorem germ_iff (tag : ι → κ) (U : κ → Set ℕ)
    (hn : ∀ i, supported S (n i)) (pr : ∀ j, Primes (U j))
    (inj : Function.Injective U) (out : ∀ j, U j ⊆ Sᶜ)
    (key : ∀ i, U (tag i) = I i \ S) (c : ι → E) :
    (∑ i, c i • column E (I i) (n i)) = 0 ↔
    (∑ i, c i • block E S I n tag i) = 0 := by
  let f := ∑ i, c i • block E S I n tag i
  have formula (a b : ℕ) (ha : supported S a) (hb : supported Sᶜ b) :
      ∑ j, f j a * chi E (U j) b = ∑ i, c i * weights E (I i) (n i) (b*a) := by
    simp only [f,Finset.sum_apply,Pi.smul_apply,block,ite_apply,Pi.zero_apply,
      smul_eq_mul,Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    simp [mul_ite,ite_mul,key,split_weight (E := E) (I i) (hn i) ha hb,mul_assoc]
  rw [cancel_iff]
  constructor
  · intro h
    change f = 0
    funext j a
    by_cases ha : supported S a
    · have lin := Fintype.linearIndependent_iff.mp (chi_li (E := E) U pr inj) (fun l => f l a)
      suffices zero : (∑ l, f l a • (chi E (U l) : ℕ → E)) = 0 from lin zero j
      funext b
      simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply]
      by_cases hb : supported Sᶜ b
      · rw [formula a b ha hb,h]
      apply Finset.sum_eq_zero
      intro l _
      have no : ¬supported (U l) b := fun t => hb ⟨t.1,fun p hp d => out l (t.2 p hp d)⟩
      simp [chi,no]
    · simp only [f,Finset.sum_apply,Pi.smul_apply,block,ite_apply,Pi.zero_apply]
      exact Finset.sum_eq_zero fun i _ => by simp [frac_off (E := E) (I i) (hn i) ha]
  · intro zero d
    change f = 0 at zero
    by_cases hd : d = 0
    · simp [hd,unweight,supported]
    obtain ⟨a,b,ha,hb,rfl⟩ := split_integer S d hd
    rw [← formula a b ha hb,zero]
    simp
end Lattice
