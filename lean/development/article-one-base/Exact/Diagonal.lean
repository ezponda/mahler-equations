import Exact.Angles

/-! Selection on a single diagonal, with explicit rounding and spacing. -/
noncomputable section
namespace ArticleI
variable {p q M B L n W D s count : ℕ}

theorem bandSpacing (hm : 2 ≤ M) (hp : p ≤ M) (hq : q ≤ M) (_h : 0 < q)
    {x y : ℕ} (e : x+(s+103) ≤ y) {r t : Trial}
    (b : OnBand p q M L x r) (g : OnBand p q M L y t) :
    2*r.P*q*M^(s+100) < t.P := by
  have cmp : 2*r.P < M*(M*M^x) :=
    Nat.mul_lt_mul_of_le_of_lt hm (b.2.2.2.1.trans_le (Nat.mul_le_mul_right _ hp)) (by omega)
  have f := Nat.mul_lt_mul_of_lt_of_le cmp hq (by omega)
  have pos : 0 < M := by omega
  apply (Nat.mul_lt_mul_of_pos_right f (pow_pos pos (s+100))).trans_le
  apply le_trans _ g.2.2.1
  apply le_trans _ (Nat.pow_le_pow_right pos e)
  rw [pow_add,pow_add,pow_add M s 103]
  ring_nf
  exact le_rfl

theorem sortedTrials (hm : 2 ≤ M) (hp : p ≤ M) (hq : q ≤ M) (h : 0 < q)
    {X : Finset ℕ} (num : count ≤ X.card)
    (apart : ∀ x ∈ X, ∀ y ∈ X, x < y → x+(s+103) ≤ y)
    (ok : ∀ x ∈ X, ∃ r, OnBand p q M L x r ∧ RegularAngle M r) :
    ∃ rs : List Trial, rs.length = count ∧
      (∀ r ∈ rs, (∃ x, OnBand p q M L x r) ∧ RegularAngle M r) ∧
      rs.Pairwise (fun r t => 2*r.P*q*M^(s+100) < t.P) := by
  have all (x) : ∃ r, x ∈ X → OnBand p q M L x r ∧ RegularAngle M r := by
    by_cases hx : x ∈ X
    · obtain ⟨r,g⟩ := ok _ hx
      exact ⟨r,fun _ => g⟩
    exact ⟨⟨1,1,1,0,by decide⟩,fun a => (hx a).elim⟩
  choose r u using all
  let xs := X.sort (· ≤ ·)
  have mem (x) (hx : x ∈ xs) := (Finset.mem_sort _).mp hx
  refine ⟨(xs.map r).take count,List.length_take_of_le (by simpa [xs] using num),?_,?_⟩
  · intro t ht
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp (List.mem_of_mem_take ht)
    exact ⟨⟨x,(u x (mem x hx)).1⟩,(u x (mem x hx)).2⟩
  · apply List.Pairwise.take
    rw [List.pairwise_map]
    exact List.Pairwise.imp_of_mem (fun {x y} a b e =>
      bandSpacing hm hp hq h (apart x (mem _ a) y (mem _ b) e)
        (u x (mem x a)).1 (u y (mem y b)).1) X.sortedLT_sort.pairwise

theorem diagonalTrials (hp : p.Prime) (hq : q.Prime) (ne : p ≠ q)
    (pm : p ≤ M) (qm : q ≤ M) (hb : M^36 ≤ B)
    (width : W = gridWidth n) (height : W*W ≤ D)
    (many : 17*(9+3*(s+103)*count) < 4*2^n) :
    ∃ (L : ℕ) (rs : List Trial), B ≤ L ∧ L ≤ B*M^(W+D+2) ∧ rs.length = count ∧
      (∀ r ∈ rs, (∃ x, OnBand p q M L x r) ∧ RegularAngle M r) ∧
      rs.Pairwise (fun r t => 2*r.P*q*M^(s+100) < t.P) := by
  have hm := hp.two_le.trans pm
  have mp : 0 < M := by omega
  have bp : 0 < B := lt_of_lt_of_le (pow_pos mp _) hb
  have cop := (Nat.coprime_primes hp hq).mpr ne
  have levels (l : ℕ) : ∃ t, p*B*M^l ≤ t ∧ t ≤ p*B*M^l*q := by
    obtain ⟨i,u,v⟩ := roundedPower (a:=1) (t:=p*B*M^l) Nat.one_pos
      (show 0 < p*B*M^l from Nat.mul_pos (Nat.mul_pos hp.pos bp) (pow_pos mp _)) hq.one_lt
    exact ⟨_,u,v.le⟩
  choose level bounds using levels
  let good := fun x y => ∃ r, OnBand p q M (level (x+y)) x r ∧ RegularAngle M r
  have fail (x y) (a : core W D x y) (h : ¬good x y) :
      ∃ c, Nonempty (Obstruction p q M B x y (x+y) 3 36 c) := by
    obtain ⟨r,b,u⟩ := trialExists hp.one_lt hq.one_lt cop hm bp (bounds (x+y)).1
    exact failedTrial hm hb a.1 b u (productCeiling pm qm b (bounds _).2)
      (fun e => h ⟨r,b,e⟩)
  obtain ⟨l,X,le,num,ok,apart⟩ := selectGood hm hb cop width height (by omega) many good fail
  have hit (x) (hx : x ∈ X) :
      ∃ r, OnBand p q M (level l) x r ∧ RegularAngle M r := by
    obtain ⟨a,_,g⟩ := ok _ hx
    unfold good at g
    rwa [Nat.add_sub_of_le a] at g
  obtain ⟨rs,u,g,k⟩ := sortedTrials hm pm qm hq.pos num apart hit
  refine ⟨level l,rs,?_,?_,u,g,k⟩
  · exact (Nat.le_mul_of_pos_left B hp.pos).trans
      ((Nat.le_mul_of_pos_right _ (pow_pos mp l)).trans (bounds l).1)
  · apply (bounds l).2.trans
    have e := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_right B pm)
      (Nat.pow_le_pow_right mp le)) qm
    exact e.trans_eq (by rw [pow_add M (W+D)];ring)
end ArticleI
