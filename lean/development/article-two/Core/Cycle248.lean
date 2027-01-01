import Core.Compare248
noncomputable section
namespace II248
open II246 II247 II176 Finset
variable {m n q : ℕ}
def Torsion (q m n : ℕ) := ∃ k i j : ℕ, 0 < k ∧ m^k*q^i = n^k*q^j
theorem loop (hq : 2 ≤ q) (S : Finset ℕ) (start : S.Nonempty)
    (pos : ∀ a ∈ S, 0 < a)
    (next : ∀ a ∈ S, ∃ b ∈ S, ∃ i j : ℕ, m*a*q^i = n*b*q^j) :
    Torsion q m n := by
  choose g hg using fun a : S => next a.val a.property
  let G : S → S := fun a => ⟨g a,(hg a).1⟩
  have P (a : S) (k : ℕ) : ∃ i j : ℕ, m^k*a.val*q^i = n^k*(G^[k] a).val*q^j := by
    induction k with
    | zero => exact ⟨0,0,by simp⟩
    | succ k ih =>
      obtain ⟨i,j,e⟩ := ih
      obtain ⟨r,s,h⟩ := (hg (G^[k] a)).2
      refine ⟨i+r,j+s,?_⟩
      rw [Function.iterate_succ_apply']
      calc
        _ = m*q^r*(m^k*a.val*q^i) := by ring
        _ = n^k*q^j*(m*(G^[k] a).val*q^r) := by rw [e];ring
        _ = _ := by rw [h];unfold G;ring
  obtain ⟨a,ha⟩ := start
  let F : ℕ → S := fun i => G^[i] ⟨a,ha⟩
  have dup : ∃ i j, i < j ∧ F i = F j := by
    by_contra! hne
    suffices hf : Finite ℕ from not_finite ℕ
    apply Finite.of_injective F
    intro i j e
    exact le_antisymm (le_of_not_gt fun h => hne j i h e.symm)
      (le_of_not_gt fun h => hne i j h e)
  obtain ⟨i,j,hij,e⟩ := dup
  obtain ⟨r,s,H⟩ := P (F i) (j-i)
  have eq : G^[j-i] (F i) = F i := by
    unfold F
    rw [← Function.iterate_add_apply,Nat.sub_add_cancel hij.le]
    exact e.symm
  rw [eq,mul_right_comm,mul_right_comm (n^_)] at H
  exact ⟨j-i,r,s,by omega,Nat.eq_of_mul_eq_mul_right (pos _ (F i).property) H⟩
variable {k : Type} [Field k] [IsAlgClosed k]
theorem small (f : kˣ →* ℂ) (inj : Function.Injective f) (unit : ∀ x, ‖f x‖ = 1)
    (hq : 2 ≤ q) (cq : Nat.card (rootsOfUnity q k) = q)
    (hm : 0 < m) (cm : Nat.card (rootsOfUnity m k) = m)
    (hn : 0 < n) (cn : Nat.card (rootsOfUnity n k) = n)
    (d : kˣ →₀ ℚ) (hd : W q d = 0) (nz : d ≠ 0) (v : ℚ) (hv : ‖(v:ℂ)‖ ≤ 1) (u : kˣ →₀ ℚ)
    (e : pull m d - v • pull n d = pull q u - u) : Torsion q m n := by
  classical
  have ex : ∃ a : ℕ, psi f d a ≠ 0 := by
    by_contra! h
    apply nz
    apply detects f inj
    intro a
    by_cases ha : a = 0
    · simpa [ha,hd,hat] using (push f q d 0).symm
    exact (div_eq_zero_iff.mp (h a)).resolve_right (by exact_mod_cast ha)
  obtain ⟨a,ha⟩ := ex
  obtain ⟨B,hB⟩ := bound f unit d
  obtain ⟨N,hN⟩ := exists_nat_gt (B / ‖psi f d a‖)
  let S := (range N).filter fun b => ‖psi f d a‖ ≤ ‖psi f d b‖
  have mem (b : ℕ) (hb : ‖psi f d a‖ ≤ ‖psi f d b‖) : b ∈ S := by
    refine mem_filter.mpr ⟨mem_range.mpr ?_,hb⟩
    conv_rhs at hb => rw [psi,norm_div,Complex.norm_natCast]
    have pb : b ≠ 0 := by intro z; simp [z,ha] at hb
    have le := ((le_div_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero pb : (0:ℝ) < b)).mp hb).trans (hB b)
    have E := (le_div_iff₀ (norm_pos_iff.mpr ha)).mpr (by rwa [mul_comm] : (b:ℝ)*‖psi f d a‖ ≤ B)
    exact_mod_cast E.trans_lt hN
  have live (b) (h : b ∈ S) := (norm_pos_iff.mp ((norm_pos_iff.mpr ha).trans_le (mem_filter.mp h).2))
  refine loop hq S ⟨a,mem a le_rfl⟩ (fun b h => Nat.pos_of_ne_zero ?_) ?_
  · intro z
    exact live b h (by simp [z,psi])
  intro b hb
  obtain ⟨c,i,j,E,H⟩ := compare f inj unit hq cq hm cm hn cn d hd v u e b (live b hb)
  refine ⟨c,mem c ((mem_filter.mp hb).2.trans ?_),j,i,E⟩
  rw [H,norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) hv
variable {l : ℕ} [hp : Fact l.Prime] [CharP k l] [Algebra (ZMod l) k]
    [Algebra.IsAlgebraic (ZMod l) k]
include hp in
theorem collision (hq : 2 ≤ q) (cq : q.Coprime l)
    (hm : 0 < m) (cm : m.Coprime l) (hn : 0 < n) (cn : n.Coprime l)
    (d : kˣ →₀ ℚ) (nz : ¬ II106.cob q d) (v : ℚ)
    (e : II106.cob q (fun y => d (y^m) - v*d (y^n))) : Torsion q m n := by
  obtain ⟨f,inj⟩ := character (k:=k) l
  have unit (x : kˣ) : ‖f x‖ = 1 :=
    Complex.norm_eq_one_of_pow_eq_one (by rw [← map_pow,pow_orderOf_eq_one,map_one]) (torsion l x).ne'
  have card (u : ℕ) (hu : 0 < u) (cu : u.Coprime l) : Nat.card (rootsOfUnity u k) = u := by
    by_cases h : u = 1
    · simp [h]
    exact rootCard (by omega) cu
  have H := normalCanon hq cq d
  have ne := mt (normalIff hq cq H).mpr nz
  obtain ⟨a,ha⟩ := H.2
  obtain ⟨b,hb⟩ := e
  let c := canon q d
  let u := b - pull m a + v • pull n a
  have E : pull m c - v • pull n c = pull q u - u := by
    ext x
    simp only [u,pull_apply hm,pull_apply hn,pull_apply (by omega : 0 < q),Finsupp.sub_apply,
      Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul,c,← pow_mul,mul_comm q m,mul_comm q n]
    have A := ha (x^m)
    have B := ha (x^n)
    simp only [← pow_mul] at A B
    linear_combination hb x - A + v*B
  have Cq := card q (by omega) cq
  by_cases hv : ‖(v:ℂ)‖ ≤ 1
  · exact small f inj unit hq Cq hm (card m hm cm) hn (card n hn cn) c H.1 ne v hv u E
  have vn : v ≠ 0 := by intro z; simp [z] at hv
  have rev : pull n c - v⁻¹ • pull m c = pull q ((-v⁻¹) • u) - (-v⁻¹) • u := by
    ext x
    have e' := DFunLike.congr_fun E x
    simp only [Finsupp.sub_apply,Finsupp.smul_apply,smul_eq_mul,pull_apply (by omega : 0 < q)] at *
    field_simp
    <;> linear_combination -e'
  have hv' : ‖((v⁻¹:ℚ):ℂ)‖ ≤ 1 := by rw [Rat.cast_inv,norm_inv]; exact inv_le_one_of_one_le₀ (le_of_not_ge hv)
  obtain ⟨k,i,j,p,h⟩ := small f inj unit hq Cq hn (card n hn cn) hm (card m hm cm) c H.1 ne _ hv' _ rev
  exact ⟨k,j,i,p,h.symm⟩
end II248
