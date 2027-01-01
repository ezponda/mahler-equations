import Core.Edge270
namespace II271
open II249
theorem split {q b : ℕ} (hq : 2 ≤ q) (hb : 2 ≤ b) :
    (∃ k j c : ℕ, 0 < k ∧ 0 < c ∧ Nat.Coprime c q ∧ b^k = q^j*c) ∨
    (∃ a m : ℕ, 1 < a ∧ 0 < m ∧ Nat.Coprime m q ∧ b = m*a ∧
      (∃ t : ℕ, a ∣ q^t) ∧ ∀ i j r : ℕ, a^i = a^j * Q q^r → a^i = a^j) := by
  obtain ⟨a,m,pa,h,pm,cm,e,_⟩ := II262.cover (by omega : 0 < q) (by omega : 0 < b)
  by_cases z : a = 1
  · exact Or.inl ⟨1,0,m,by decide,pm,cm,by simpa [z] using e⟩
  have big : 1 < a := by omega
  by_cases H : ∀ i j r : ℕ, a^i = a^j * Q q^r → a^i = a^j
  · exact Or.inr ⟨a,m,big,pm,cm,e,h,H⟩
  push Not at H
  obtain ⟨i,j,r,E,ne⟩ := H
  have pos := pow_pos (show 0 < Q q from lt_trans Nat.zero_lt_one (prim hq)) r
  have gt : j < i := by
    by_contra! le
    have low := Nat.le_mul_of_pos_right (a^j) pos
    exact ne (le_antisymm (Nat.pow_le_pow_right pa le) (E.symm ▸ low))
  have A : a^(i-j) = Q q^r := by
    apply Nat.eq_of_mul_eq_mul_left (pow_pos pa j)
    rw [← pow_add,Nat.add_sub_of_le gt.le,E]
  have pg : 0 < g q := by
    by_contra! l
    have B := base hq
    rw [show g q = 0 by omega,pow_zero] at B
    omega
  refine Or.inl ⟨(i-j)*g q,r,m^((i-j)*g q),Nat.mul_pos (by omega) pg,
    pow_pos pm _,cm.pow_left _,?_⟩
  rw [e,mul_pow,mul_comm, pow_mul a,A,← pow_mul,Nat.mul_comm r, pow_mul,base hq]

open II106 II185 II265 II266
variable {K L : Type} [Field K] [CharZero K] [NormedField L]
    {l q : ℕ} [hp : Fact l.Prime] [NormedAlgebra ℚ_[l] L]
    {I : Type} {G : I → Type} {C : Type} [Field C] [IsAlgClosed C]
    [CharP C l] [Algebra (ZMod l) C] [Algebra.IsAlgebraic (ZMod l) C]
    [Algebra.IsAlgebraic ℚ K] [IsAlgClosed K] [IsAlgClosure ℚ_[l] L] [Algebra K ℂ]
set_option maxHeartbeats 1000000 in
theorem orbit (t : Data l q I G) (j : K →+* L) (N : I → Set (K × K))
    (F : ∀ b : Block N, G b.1 → Germ K) (hq : 2 ≤ q) (c : Nat.Coprime q l)
    (test : II106.tests C t)
    (nodes : ∀ i, ∀ x ∈ N i, ‖j x.1‖ = 1 ∧ ‖j x.2‖ < 1)
    (sol : ∀ b g, solves t b.1 b.2.val g (F b g))
    (B : Block N) (g : G B.1) (b : ℕ) (hb : 2 ≤ b) :
    AlgebraicIndependent II185.base (fun n : ℕ => atN (scalar (F B g)) (b^n)) := by
  rcases split hq hb with ⟨k,r,m,pk,pm,cm,e⟩|⟨a,m,pa,pm,cm,e,da,sep⟩
  · have act := II108.activeOfTests t j test nodes
    have big : 1 < q^r*m := e ▸ one_lt_pow₀ (show 1 < b by omega) pk.ne'
    apply II265.orbit (by omega : 0 < b) _ (fun n => k*n)
    simp only [pow_mul b k,e]
    exact II270.subseq t hq c _ _ _ _ (sol B g) (act B 1 (.inl rfl)) (act B l (.inr rfl))
      (terminal t j N F hq c test nodes sol B g) r m pm cm big
  · let i : ℕ → I := fun _ => B.1
    let A : ℕ → ℕ := fun n => a^n
    have pos (n) : 0 < A n := pow_pos (by omega : 0 < a) n
    have dvd (n) : ∃ t : ℕ, A n ∣ q^t := by
      obtain ⟨d,h⟩ := da
      exact ⟨d*n,by rw [pow_mul]; exact pow_dvd_pow_of_dvd h n⟩
    have T := II258.tests53 t test hq c i A pos dvd
      (fun r s _ h => (pow_right_strictMono₀ pa).injective h)
      (.inl ⟨fun _ _ => rfl,sep⟩)
    let z : ℕ → II261.Idx q G N i := fun n =>
      ⟨⟨⟨n,B.2⟩,g,m^n,0,0,0⟩,pow_pos pm n,cm.pow_left n⟩
    have inj : Function.Injective z := fun _ _ h => congrArg
      (fun y : II261.Idx q G N i => y.val.1.1) h
    have ai := (II261.germs t i A pos N F j hq c T nodes sol).comp z inj
    convert ai using 1
    funext n
    rw [atN,dite_eq_left (pow_pos (by omega : 0 < b) n)]
    simp only [Function.comp_apply,II261.germ,z,A,i,II260.obs,Function.iterate_zero_apply,
      scalar,PowerSeries.map_expand]
    congr 3
    rw [e,mul_pow]
end II271
