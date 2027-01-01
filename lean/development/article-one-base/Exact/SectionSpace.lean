import Exact.FixedTest

/-! A finite system with polynomial coefficients after one dilation.
The denominator is cleared before a section is taken. -/
noncomputable section
namespace ArticleI
open PowerSeries Submodule Finset
open scoped Classical
variable {L T : Set Series} {u v : Series} {h b p : ℕ}

def shifts (h : ℕ) (L : Set Series) :=
  span K {x | ∃ j ≤ h, ∃ u ∈ L, x = X^j*u}

theorem shiftMem (hu : u ∈ L) {j : ℕ} (hj : j ≤ h) :
    X^j * u ∈ shifts h L := subset_span ⟨_,hj,u,hu,rfl⟩

theorem shiftBase (h : ℕ) (hu : u ∈ L) : u ∈ shifts h L := by
  simpa using shiftMem hu (Nat.zero_le h)

theorem shiftBound (le : h ≤ b) (sub : L ⊆ T) : shifts h L ≤ shifts b T := by
  apply span_mono
  rintro _ ⟨j,hj,u,hu,rfl⟩
  exact ⟨j,hj.trans le,u,sub hu,rfl⟩

theorem shiftScale {j : ℕ} (hj : j ≤ b) (hu : u ∈ shifts h L) :
    X^j*u ∈ shifts (b+h) L := by
  induction hu using span_induction with
  | mem v hv =>
    obtain ⟨l,hl,v,m,rfl⟩ := hv
    rw [← mul_assoc,← pow_add]
    exact shiftMem m (Nat.add_le_add hj hl)
  | zero => simp
  | add x y _ _ a c => rw [mul_add];exact add_mem a c
  | smul a v _ e => rw [mul_smul_comm];exact smul_mem _ a e

theorem polyScale (D : Polynomial K) (hu : u ∈ shifts h L) :
    (D:Series)*u ∈ shifts (D.natDegree+h) L := by
  have e : (D : Series) = ∑ i ∈ range (D.natDegree+1), D.coeff i • (X^i : Series) := by
    ext n
    rw [Polynomial.coeff_coe,map_sum,sum_eq_single n]
    · simp [coeff_X_pow]
    · intro i _ ne;simp [coeff_X_pow,Ne.symm ne]
    intro a
    rw [mem_range] at a
    simp [Polynomial.coeff_eq_zero_of_natDegree_lt (show D.natDegree < n by omega)]
  rw [e,Finset.sum_mul]
  apply Submodule.sum_mem
  intro i hi
  rw [smul_mul_assoc]
  exact smul_mem _ _ (shiftScale (Nat.le_of_lt_succ (mem_range.mp hi)) hu)

def joins (L T : Set Series) := Set.image2 (· * ·) L T

theorem shiftProduct (hu : u ∈ shifts h L) (hv : v ∈ shifts b T) :
    u*v ∈ shifts (h+b) (joins L T) := by
  induction hu using span_induction with
  | mem w hw =>
    obtain ⟨j,hj,x,hx,rfl⟩ := hw
    induction hv using span_induction with
    | mem z hz =>
      obtain ⟨i,hi,y,hy,rfl⟩ := hz
      rw [mul_mul_mul_comm,← pow_add]
      exact shiftMem (show x*y ∈ joins L T from ⟨x,hx,y,hy,rfl⟩) (Nat.add_le_add hj hi)
    | zero => simp
    | add z t _ _ a c => rw [mul_add];exact add_mem a c
    | smul a t _ e => rw [mul_smul_comm];exact smul_mem _ a e
  | zero => simp
  | add z t _ _ a c => rw [add_mul];exact add_mem a c
  | smul a t _ e => rw [smul_mul_assoc];exact smul_mem _ a e

def sectionSystem (p : ℕ) (L : Set Series) :=
  L.Finite ∧ ∃ (D : Polynomial K) (b : ℕ), (D:Series) ≠ 0 ∧
    ∀ x ∈ L, (D:Series)*x ∈ shifts b (V p '' L)

def inSystem (p : ℕ) (u : Series) := ∃ L, sectionSystem p L ∧ u ∈ L

theorem systemUnion (l : sectionSystem p L) (t : sectionSystem p T) :
    sectionSystem p (L ∪ T) := by
  obtain ⟨a,D,m,nd,x⟩ := l
  obtain ⟨c,E,n,ne,y⟩ := t
  refine ⟨a.union c,D*E,E.natDegree+m+(D.natDegree+n),?_,?_⟩
  · rw [Polynomial.coe_mul];exact mul_ne_zero nd ne
  intro z hz
  rw [Polynomial.coe_mul]
  rcases hz with s|s
  · rw [mul_comm (D:Series),mul_assoc]
    exact shiftBound (Nat.le_add_right _ _) (Set.image_mono Set.subset_union_left) (polyScale E (x z s))
  · rw [mul_assoc]
    exact shiftBound (Nat.le_add_left _ _) (Set.image_mono Set.subset_union_right) (polyScale D (y z s))

theorem systemProduct (hp : 0 < p) (a : inSystem p u) (b : inSystem p v) :
    inSystem p (u*v) := by
  obtain ⟨L,⟨l,D,m,nd,x⟩,hu⟩ := a
  obtain ⟨T,⟨t,E,n,ne,y⟩,hv⟩ := b
  refine ⟨joins L T,⟨l.image2 (· * ·) t,D*E,m+n,?_,?_⟩,u,hu,v,hv,rfl⟩
  · rw [Polynomial.coe_mul];exact mul_ne_zero nd ne
  rintro _ ⟨z,hz,w,hw,rfl⟩
  rw [Polynomial.coe_mul,mul_mul_mul_comm]
  apply shiftBound le_rfl _ (shiftProduct (x z hz) (y w hw))
  rintro _ ⟨_,⟨r,hr,rfl⟩,_,⟨s,hs,rfl⟩,rfl⟩
  exact ⟨r*s,⟨r,hr,s,hs,rfl⟩,by simp only [Vexpand hp.ne',map_mul]⟩

theorem systemOne (hp : 0 < p) : sectionSystem p {1} := by
  refine ⟨Set.finite_singleton _,1,0,by simp,?_⟩
  rintro x (rfl : x = 1)
  simp only [Polynomial.coe_one,one_mul]
  exact shiftBase _ ⟨1,rfl,by rw [Vexpand hp.ne',map_one]⟩

theorem systemPow (hp : 0 < p) (a : inSystem p u) (n : ℕ) : inSystem p (u^n) := by
  induction n with
  | zero => rw [pow_zero];exact ⟨_,systemOne hp,rfl⟩
  | succ n ih => rw [pow_succ];exact systemProduct hp ih a

theorem systemFinite (hp : 0 < p) (s : Set Series) (fin : s.Finite)
    (mem : ∀ u ∈ s, inSystem p u) : ∃ L, sectionSystem p L ∧ s ⊆ L := by
  induction s,fin using Set.Finite.induction_on with
  | empty => exact ⟨_,systemOne hp,Set.empty_subset _⟩
  | @insert x s h _ ih =>
    obtain ⟨L,l,r⟩ := ih (fun z hz => mem z (Set.mem_insert_of_mem _ hz))
    obtain ⟨T,t,v⟩ := mem x (Set.mem_insert _ _)
    exact ⟨_,systemUnion l t,Set.insert_subset (Or.inr v) (r.trans Set.subset_union_left)⟩
end ArticleI
