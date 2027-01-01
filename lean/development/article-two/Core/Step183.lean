import Core.Base183
noncomputable section
namespace II183
open II181
open II107 (letter dcoprime)
open PowerSeries II105 II106
variable {K : Type} [Field K] [CharZero K] {Ω ι : Type} [NormedField Ω] [CompleteSpace Ω] [Algebra K Ω] {l q : ℕ} [Fact l.Prime]
    {I : Type} {G : I → Type} (t : Data l q I G)
variable (N : I → Set (K × K)) (α : K) (F : ∀ b : Block N, G b.1 → Germ K)

def formal (hq : 2 ≤ q) (H : ℕ) (u : Index q G N) :=
  expand (q^H*u.val.2.2.1) (by have := u.property.1; positivity)
    (II108.plain F u)

def Child (u v : Index q G N) :=
  ∃ d ∈ alphabet t u.val.1.1, II108.tag v = II108.tag u ∧
    II108.lab v = II108.lab u*d ∧ (II108.jet v).1 ≤ (II108.jet u).1 ∧
    (II108.jet v).2.1 ≤ (II108.jet u).2.1 ∧ (II108.jet v).2.2 ≤ (II108.jet u).2.2

set_option maxHeartbeats 2200000 in
theorem oneStep (Y : ι → PowerSeries K) (y : ι → Ω)
    (h : ∀ b g, solves t b.1 b.2.val g (F b g)) (hq : 2 ≤ q)
    (hl : Nat.Coprime q l) (ha : ‖algebraMap K Ω α‖ < 1)
    (H : ℕ) (z : Index q G N)
    (ih : ∀ v, Child t N z v → Rep α Y y (formal N F hq (H+1) v) (II181.valAt N Ω α F (H+1) v)) :
    Rep α Y y (formal N F hq H z) (II181.valAt N Ω α F H z) := by
  rw [rowIdentity t N α F h hq hl ha]
  rcases z with ⟨⟨b,g,n,j,r,s⟩,hn,hc⟩
  change 0 < n at hn
  change Nat.Coprime n q at hc
  have np : 0 < q^H*n := by positivity
  simp only [formal,II108.plain,II181.pairEq t _ _ _ _ (h b g),II181.thetaAdd,II181.thetaSum,
    map_add,map_sum,row,sum_add_row,sum_rows]
  apply add
  · by_cases hr : r = 0 ∧ s = 0
    · simpa [rowValue,hr] using constant (Y:=Y) (y:=y) (jetReg t _ g j _ np α ha)
    · simp [hr,rowValue]; exact zero
  apply sums
  intro d hd
  have big := letter t b.1 hq d hd
  have nz : q*d ≠ 0 := by omega
  have dp : 0 < d := Nat.pos_of_ne_zero (by intro e; simp [e] at big)
  have good : 0 < n*d ∧ Nat.Coprime (n*d) q := ⟨by positivity,hc.mul_left (dcoprime t _ d hd hl)⟩
  have next (a c : ℕ) (ar : a ≤ r) (cs : c ≤ s) (i : ℕ) (ij : i ≤ j) :
      Rep α Y y (expand (q^H*n) np.ne' (expand (q*d) nz (theta^[i] (hassePair a c (F b g)))))
        (rowValue (shifted N b g (n*d) i a c) (II181.valAt (q:=q) N Ω α F (H+1))) := by
    rw [shifted,dif_pos good,coordinateValue,← expand_mul]
    have E := ih ⟨⟨b,g,n*d,i,a,c⟩,good⟩ ⟨d,hd,rfl,rfl,ij,ar,cs⟩
    convert E using 2
    unfold formal II108.plain
    congr 1
    dsimp
    ring
  have prod := fun (p : Polynomial K) (a c : ℕ) (ar : a ≤ r) (cs : c ≤ s) =>
    product p j (q*d) nz _ np _ _ (next a c ar cs)
  rw [II181.pairBranch,thetaAdd,thetaAdd]
  simp only [II106.subst,dite_eq_left nz,hasse_expandParameters,Finset.sum_add_distrib,map_add]
  apply add
  · apply add
    · simp only [scalar_row]; exact prod (weight t b.1 b.2.val d) r s le_rfl le_rfl
    · by_cases hr : d = l ∧ 0 < r
      · simp only [ite_eq_left hr,scalar_row]; exact prod (liftP K (t.B b.1)) (r-1) s (by omega) le_rfl
      · simp [hr,rowValue]; exact zero
  · by_cases hs : d = 1 ∧ 0 < s
    · simp only [ite_eq_left hs,scalar_row]; exact prod (liftP K (t.D b.1)) r (s-1) le_rfl (by omega)
    · simp [hs,rowValue]; exact zero
end II183
