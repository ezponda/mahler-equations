import Core.Equation269
noncomputable section
namespace II270
open II185 II265 II266 II106 II107 II105 II269 II268
variable {K : Type} [Field K] [CharZero K] [Algebra K ℂ]
    {l q : ℕ} [Fact l.Prime] {I : Type} {G : I → Type} (t : Data l q I G)
theorem edge (hq : 2 ≤ q) (cq : Nat.Coprime q l) (i : I) (g : G i) (x : K × K) (f : Germ K)
    (hf : solves t i x g f) (d : ℕ) (hd : d ∈ alphabet t i) (wd : weight t i x d ≠ 0)
    (lt : ℕ → ℕ → Prop)
    (extreme : ∀ n, 0 < n → ∀ e ∈ alphabet t i, e ≠ d → weight t i x e ≠ 0 → lt (n*d) (n*e)) :
    Edge base q d lt (fun h n => atN (scalar f) (q^h*n)) := by
  classical
  intro h n pn cn S mem
  have p := Nat.mul_pos (pow_pos (by omega : 0 < q) h) pn
  let W := fun e => lift _ p (weight t i x e).toPowerSeries
  let V := fun e => atN (scalar f) (q^(h+1)*(n*e))
  have sub (y : Fr) (hy : y ∈ base) : y ∈ S := S.algebraMap_mem (⟨y,hy⟩ : base)
  have ws (e) : W e ∈ S := sub _ (poly _ p _)
  have rem : ∑ e ∈ (alphabet t i).erase d, W e * V e ∈ S := by
    apply S.sum_mem
    intro e he
    obtain ⟨ne,hd'⟩ := Finset.mem_erase.mp he
    by_cases z : weight t i x e = 0
    · simp [W,z]
    have pe : 0 < e := Nat.pos_of_ne_zero (fun ez => by
      have := letter t i hq e hd'; simp [ez] at this)
    exact S.mul_mem (ws e) (mem _ (Nat.mul_pos pn pe)
      (cn.mul_left (dcoprime t i e hd' cq)) (extreme n pn e hd' ne z))
  have wn : W d ≠ 0 := nz _ p _ wd
  have inv : (W d)⁻¹ ∈ S := sub _ (base.inv_mem (poly _ p _))
  have rat := sub _ (rational t (K:=K) i g _ p)
  dsimp only
  rw [equation t hq i g x f hf _ p]
  have Eq : ∀ e : ℕ, q^h*n*(q*e) = q^(h+1)*(n*e) := by intro e; rw [pow_succ]; ring
  simp_rw [Eq]
  change lift _ p (input t K i g) + ∑ e ∈ alphabet t i, W e * V e ∈ S ↔ V d ∈ S
  rw [← Finset.add_sum_erase _ _ hd]
  constructor
  · intro a
    have H := S.sub_mem (S.sub_mem a rat) rem
    rw [add_sub_cancel_left,add_sub_cancel_right] at H
    simpa only [inv_mul_cancel_left₀ wn] using S.mul_mem inv H
  exact fun a => S.add_mem rat (S.add_mem (S.mul_mem (ws d) a) rem)

theorem subseq (hq : 2 ≤ q) (cq : Nat.Coprime q l) (i : I) (g : G i) (x : K × K) (f : Germ K)
    (hf : solves t i x g f) (w1 : weight t i x 1 ≠ 0) (wl : weight t i x l ≠ 0)
    (term : ∀ H : ℕ, AlgebraicIndependent base (fun n : lab q => atN (scalar f) (q^H*n.val)))
    (j c : ℕ) (pc : 0 < c) (cc : Nat.Coprime c q) (big : 1 < q^j*c) :
    AlgebraicIndependent base (fun r : ℕ => atN (scalar f) ((q^j*c)^r)) := by
  classical
  let v := fun h n : ℕ => atN (scalar f) (q^h*n)
  simp only [mul_pow,← pow_mul]
  by_cases z : c = 1
  · have pj : 0 < j := Nat.pos_of_ne_zero (fun e => by simp [z,e] at big)
    let S := (alphabet t i).filter (fun d => weight t i x d ≠ 0)
    have mem : l ∈ S := Finset.mem_filter.mpr ⟨by simp [alphabet],wl⟩
    let d := S.max' ⟨l,mem⟩
    have bd : 1 < d := lt_of_lt_of_le (Fact.out : l.Prime).one_lt (Finset.le_max' _ _ mem)
    obtain ⟨hd,wd⟩ := Finset.mem_filter.mp (S.max'_mem ⟨l,mem⟩)
    have E : Edge base q d (fun a b => b < a) v := by
      apply edge t hq cq i g x f hf d hd wd
      intro n pn e he ne we
      exact Nat.mul_lt_mul_of_pos_left (lt_of_le_of_ne (Finset.le_max' S e
        (Finset.mem_filter.mpr ⟨he,we⟩)) ne) pn
    apply extreme (by omega : 0 < d) (dcoprime t i d hd cq) (fun a b => b < a) (fun _ => lt_irrefl _)
      (fun _ _ _ p h => Nat.mul_lt_mul_of_pos_right h p) (fun _ _ _ h g => lt_trans g h) v E term j c pc cc
    intro a b H ab bh
    simp only [z,one_pow,one_mul]
    exact pow_lt_pow_right₀ bd (by
      have := Nat.mul_lt_mul_of_pos_left ab pj
      have := Nat.mul_le_mul_left j bh
      omega)
  have E : Edge base q 1 (fun a b => a < b) v := by
    apply edge t hq cq i g x f hf 1 (by simp [alphabet]) w1
    intro n pn e he ne _
    have pe : 0 < e := Nat.pos_of_ne_zero (fun ez => by
      have := letter t i hq e he; simp [ez] at this)
    exact Nat.mul_lt_mul_of_pos_left (by omega) pn
  apply extreme (by decide : 0 < 1) (Nat.coprime_one_left q) _ (fun _ => lt_irrefl _)
    (fun _ _ _ p h => Nat.mul_lt_mul_of_pos_right h p) (fun _ _ _ h g => lt_trans h g) v E term j c pc cc
  intro a b H ab _
  simpa only [one_pow,mul_one] using pow_lt_pow_right₀ (by omega : 1 < c) ab
end II270
