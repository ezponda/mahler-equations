import Core.Head244
noncomputable section
namespace II244
open II242 II243 WittVector Finset
open scoped Classical
variable {K : Type} [Field K] {l n : ℕ} [hp : Fact l.Prime] [CharP K l]
variable (f : Form K n l) (c : Fin n → WittVector l K)
theorem scalarRow (i : Fin n) (hi : f.order i = 0)
    (x z : Fin n → K)
    (low : ∀ j, f.level j < f.level i → f.order j = 0 → x j = z j)
    (prev : Option (Fin n)) (d : K)
    (pred : Fin (f.extra i))
    (cp : (f.coef i pred).coeff 0 = d)
    (wp : f.input i pred (f.level i) = prev) (tp : f.twist i pred = false)
    (rest : ∀ t, t ≠ pred → (f.coef i t).coeff 0 = 0) :
    let s := f.level i
    run (lay f c) x i - run (lay f c) z i =
      (f.a i)^(l^s)*(x i-z i) + (f.b i)^(l^s)*(x i^l-z i^l) +
        d^(l^s)*((prev.map x).getD 0-(prev.map z).getD 0) := by
  intro s
  let p := lay f c
  have selfD (k : ℕ) (hk : k < s) : (vec (l:=l) x (p.wire i)).coeff k =
      (vec (l:=l) z (p.wire i)).coeff k := by
    change (vec (l:=l) x (f.wire i)).coeff k = (vec (l:=l) z (f.wire i)).coeff k
    cases e : f.wire i k with
    | none => simp [vec,e]
    | some j =>
      obtain ⟨le,ord⟩ := f.digits _ _ _ e
      simp [vec,e,low j (le.trans_lt hk) (ord.trans hi)]
  have other (t : Fin (p.extra i)) (k : ℕ) (hk : k < s) :
      (y p x i t).coeff k = (y p z i t).coeff k := by
    have H : (vec (l:=l) x (p.input i t)).coeff k =
        (vec (l:=l) z (p.input i t)).coeff k := by
      cases e : p.input i t k with
      | none => simp [vec,e]
      | some j =>
        obtain ⟨le,ord⟩ := f.chain i t k j e
        simp [vec,e,low j (le.trans_lt hk) (Nat.eq_zero_of_le_zero (ord.trans_eq hi))]
    unfold y
    split <;> simp only [coeff_frobenius_charP,H]
  let B (r : Bool) := WittVector.map (algebraMap K K) (if r then p.b i else p.a i)
  let U (v : Fin n → K) := ∑ r, B r * selfPart p v i r
  let W (v : Fin n → K) := ∑ t, WittVector.map (algebraMap K K) (p.coef i t) * y p v i t
  let C := WittVector.map (algebraMap K K) (p.c i)
  change (C + W x + U x).coeff s - (C + W z + U z).coeff s = _
  rw [← sub_add_sub_cancel _ ((C + W x + U z).coeff s)]
  have H (r : Bool) (k : ℕ) (hk : k < s) :
      (selfPart p x i r).coeff k = (selfPart p z i r).coeff k := by
    unfold selfPart
    split <;> simp only [coeff_frobenius_charP,selfD _ hk]
  unfold U
  rw [II242.diff s _ _ _ _ H]
  conv_lhs =>
    rhs
    rw [add_right_comm,add_right_comm C (W z)]
    unfold W
    rw [II242.diff s _ _ _ _ other]
  rw [sum_eq_single_of_mem (show Fin (p.extra i) from pred) (mem_univ _)]
  swap
  · intro t _ nt
    simp [II121.reduced,p,lay,rest t nt,zero_pow (pow_ne_zero _ hp.out.ne_zero)]
  simp [Fintype.sum_bool,II121.reduced,B,selfPart,p,lay,y,vec,f.self,
    coeff_frobenius_charP,cp,wp,tp,f.hs,f.hl,hi,s]
  <;> ring
end II244
