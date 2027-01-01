import Core.Finish
import Core.JetRows
import Core.Labels
noncomputable section
namespace II108
open II105 II106 II107 Finset
open scoped Classical
variable {K : Type} [Field K] [CharZero K] {l q : ℕ} [Fact l.Prime]
    {I : Type} {G : I → Type} (t : Data l q I G) {N : I → Set (K × K)}
abbrev lab (u : Index q G N) := u.val.2.2.1
abbrev jet (u : Index q G N) : Jet := u.val.2.2.2
def kid (u : Index q G N) (d : ℕ) (a : Jet) : Coord G N :=
  ⟨u.val.1,u.val.2.1,lab u*d,a⟩
def active (t : Data l q I G) (N : I → Set (K × K)) :=
  ∀ b : Block N, ∀ d, d = 1 ∨ d = l → weight t b.1 b.2.val d ≠ 0

def part (α : K) (h : ℕ) (z : Index q G N) (d i : ℕ) : AffineRow K (Index q G N) :=
  let b := z.val.1
  let (g,n,j,r,s) := z.val.2
  let y := α^(q^h*n)
  let factor := (j.choose i : K) * ((q*d : ℕ) : K)^i
  let atY := fun p : Polynomial K => ((fun f : Polynomial K => Polynomial.X * Polynomial.derivative f)^[j-i] p).eval y
  let next := shifted (q := q) (G := G) N b g (n*d) i
  (factor * atY (weight t b.1 b.2.val d)) • next r s +
  (if d = l ∧ 0 < r then (factor * atY (liftP K (t.B b.1))) • next (r-1) s else 0) +
  (if d = 1 ∧ 0 < s then (factor * atY (liftP K (t.D b.1))) • next r (s-1) else 0)

theorem entry (α : K) (h : ℕ) (z u : Index q G N) :
    (row t N α h z).2 u = ∑ d ∈ alphabet t z.val.1.1,
      ∑ i ∈ range ((jet z).1+1), (part t α h z d i).2 u := by
  rcases z with ⟨⟨b,g,n,j,r,s⟩,hz⟩
  simp only [row,part,jet,Prod.snd_add,Finsupp.add_apply,Finsupp.zero_apply,zero_add,
    Prod.snd_sum,Finsupp.finsetSum_apply]

theorem shiftAt (b : Block N) (g : G b.1) (n i r s : ℕ) (u : Index q G N) :
    (shifted N b g n i r s).2 u = (if u.val = ⟨b,g,n,i,r,s⟩ then (1:K) else 0) := by
  unfold shifted
  split
  · rw [coordinate,Finsupp.single_apply]
    simp [Subtype.ext_iff,eq_comm]
  · next hn =>
      have ne : u.val ≠ ⟨b,g,n,i,r,s⟩ := fun e => hn (by have he : lab u = n := congrArg (fun v : Coord G N => v.2.2.1) e; rw [← he]; exact u.property)
      simp [ne]

theorem partSupport (act : active t N) (α : K) (h : ℕ) (z u : Index q G N) (d i : ℕ)
    (hi : i ≤ (jet z).1) (hn : (part t α h z d i).2 u ≠ 0) :
    weight t z.val.1.1 z.val.1.2.val d ≠ 0 ∧
    ∃ r s, u.val = kid z d (i,r,s) ∧ r ≤ (jet z).2.1 ∧ s ≤ (jet z).2.2 := by
  constructor
  · intro hw
    have ne : d ≠ 1 := fun e => act z.val.1 d (.inl e) hw
    have nl : d ≠ l := fun e => act z.val.1 d (.inr e) hw
    have zero (k : ℕ) : (fun f : Polynomial K => Polynomial.X * Polynomial.derivative f)^[k] 0 = 0 :=
      Function.iterate_fixed (by simp) k
    exact hn (by simp [part,hw,ne,nl,zero])
  · by_contra he
    push Not at he
    have ht (r s) (hr : r ≤ (jet z).2.1) (hs : s ≤ (jet z).2.2) : u.val ≠ kid z d (i,r,s) :=
      fun e => (not_lt_of_ge hs) (he r s e hr)
    have a := ht _ _ le_rfl le_rfl
    have b := ht _ _ (Nat.sub_le _ 1) le_rfl
    have c := ht _ _ le_rfl (Nat.sub_le _ 1)
    simp only [kid,jet,lab] at a b c
    apply hn
    unfold part
    dsimp only
    split_ifs <;> simp [Finsupp.smul_apply,shiftAt,a,b,c]

theorem diagonal (α : K) (h : ℕ) (z u : Index q G N) (d : ℕ)
    (hd : d ∈ alphabet t z.val.1.1) (hu : u.val = kid z d (jet z)) :
    (row t N α h z).2 u = ((q*d : ℕ):K)^(jet z).1 *
      (weight t z.val.1.1 z.val.1.2.val d).eval (α^(q^h*lab z)) := by
  rw [entry,sum_eq_single_of_mem d hd]
  · rw [sum_eq_single_of_mem (jet z).1 (mem_range.mpr (by omega))]
    · rcases z with ⟨⟨b,g,n,j,r,s⟩,hz⟩
      simp only [kid,jet,lab] at hu
      unfold part
      dsimp only [jet,lab]
      by_cases hr : 0 < r <;> by_cases hs : 0 < s <;> split_ifs <;> simp [Finsupp.smul_apply,shiftAt,hu,show (r = r-1) ↔ ¬ 0 < r by omega,show (s = s-1) ↔ ¬ 0 < s by omega,hr,hs] <;> try omega
    · intro i _ ne
      have diff (r s : ℕ) : u.val ≠ kid z d (i,r,s) := by
        intro e
        have eq := congrArg (fun v : Coord G N => v.2.2.2.1) (e.symm.trans hu)
        exact ne eq
      unfold kid lab at diff
      unfold part
      dsimp only
      split_ifs <;> simp [Finsupp.smul_apply,shiftAt,diff]
  · intro e _ ne
    apply sum_eq_zero
    intro i _
    have diff (r s : ℕ) : u.val ≠ kid z e (i,r,s) := by
      intro he
      have eq := congrArg (fun v : Coord G N => v.2.2.1) (he.symm.trans hu)
      exact ne (Nat.eq_of_mul_eq_mul_left z.property.1 eq)
    unfold kid lab at diff
    unfold part
    dsimp only
    split_ifs <;> simp [Finsupp.smul_apply,shiftAt,diff]

theorem support (act : active t N) (α : K) (h : ℕ) (z u : Index q G N)
    (hu : (row t N α h z).2 u ≠ 0) :
    ∃ d ∈ alphabet t z.val.1.1, weight t z.val.1.1 z.val.1.2.val d ≠ 0 ∧
      u.val = kid z d (jet u) ∧ (jet u).1 ≤ (jet z).1 ∧
        (jet u).2.1 ≤ (jet z).2.1 ∧ (jet u).2.2 ≤ (jet z).2.2 := by
  rw [entry] at hu
  obtain ⟨d,hd,hn⟩ := exists_ne_zero_of_sum_ne_zero hu
  obtain ⟨i,hi,he⟩ := exists_ne_zero_of_sum_ne_zero hn
  have le := Nat.le_of_lt_succ (mem_range.mp hi)
  obtain ⟨hw,r,s,e,hr,hs⟩ := partSupport t act α h z u d i le he
  have ej : jet u = (i,r,s) := congrArg (fun v : Coord G N => v.2.2.2) e
  exact ⟨d,hd,hw,by rw [ej];exact e,by rw [ej]; exact le,by rw [ej];exact hr,by rw [ej];exact hs⟩
