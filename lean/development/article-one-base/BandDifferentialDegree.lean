import BandExponent

/-! The rational-degree arithmetic used in the normalized derivative step. -/
namespace ArticleI.Manuscript
open Finset MvPolynomial
open scoped Classical

variable {S F : Type} [Field F] [Algebra K F]
    {x : S → F} {H J : ℕ} {a b : F}

lemma bandDegree_mono (h : H ≤ J) (ha : BandRationalDegree x H a) : BandRationalDegree x J a := by
  obtain ⟨P,Q,p,q,n,e⟩ := ha
  exact ⟨P,Q,p.trans h,q.trans h,n,e⟩

lemma bandDegree_const (a : K) : BandRationalDegree x 0 (algebraMap K F a) :=
  ⟨C a,1,by simp,by simp,by simp,by simp⟩

lemma bandDegree_mul (ha : BandRationalDegree x H a) (hb : BandRationalDegree x J b) :
    BandRationalDegree x (H+J) (a*b) := by
  obtain ⟨P,Q,p,q,n,e⟩ := ha
  obtain ⟨U,V,u,v,m,f⟩ := hb
  exact ⟨P*U,Q*V,(totalDegree_mul _ _).trans (add_le_add p u),
    (totalDegree_mul _ _).trans (add_le_add q v),by simpa using mul_ne_zero n m,
    by rw [e,f,map_mul,map_mul,div_mul_div_comm]⟩

lemma bandDegree_div (ha : BandRationalDegree x H a) (hb : BandRationalDegree x J b) (nz : b ≠ 0) :
    BandRationalDegree x (H+J) (a/b) := by
  obtain ⟨P,Q,p,q,n,e⟩ := ha
  obtain ⟨U,V,u,v,m,f⟩ := hb
  have un : aeval x U ≠ 0 := fun h => nz (by rw [f,h,zero_div])
  exact ⟨P*V,Q*U,(totalDegree_mul _ _).trans (add_le_add p v),
    (totalDegree_mul _ _).trans (add_le_add q u),by simpa using mul_ne_zero n un,
    by rw [e,f,map_mul,map_mul]; field_simp [n,m,un]⟩

lemma bandDegree_add (ha : BandRationalDegree x H a) (hb : BandRationalDegree x J b) :
    BandRationalDegree x (H+J) (a+b) := by
  obtain ⟨P,Q,p,q,n,e⟩ := ha
  obtain ⟨U,V,u,v,m,f⟩ := hb
  refine ⟨P*V+Q*U,Q*V,?_,(totalDegree_mul _ _).trans (add_le_add q v),
    by simpa using mul_ne_zero n m,?_⟩
  · exact (totalDegree_add _ _).trans (max_le
      ((totalDegree_mul _ _).trans (add_le_add p v)) ((totalDegree_mul _ _).trans (add_le_add q u)))
  · rw [e,f,map_add,map_mul,map_mul,map_mul]
    field_simp

lemma bandDegree_neg (ha : BandRationalDegree x H a) : BandRationalDegree x H (-a) := by
  obtain ⟨P,Q,p,q,n,e⟩ := ha
  exact ⟨-P,Q,by simpa using p,q,n,by rw [e,map_neg,neg_div]⟩

lemma bandDegree_sum {I : Type} (s : Finset I) (h : I → F) (C : ℕ)
    (deg : ∀ i ∈ s, BandRationalDegree x C (h i)) : BandRationalDegree x (s.card*C) (∑ i ∈ s,h i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (bandDegree_const (x := x) 0)
  | insert j s hj ih =>
    rw [card_insert_of_notMem hj,Nat.succ_mul,sum_insert hj,add_comm (s.card * C) C]
    exact bandDegree_add (deg j (mem_insert_self _ _)) (ih fun i hi => deg i (mem_insert_of_mem hi))

variable [Fintype S]

lemma bandDegree_charLog (x : S → Fˣ) (d : Derivation K F F) (b : S → ℤ) :
    d (↑(∏ p, x p ^ b p : Fˣ) : F) / (↑(∏ p, x p ^ b p : Fˣ) : F) =
      ∑ p, (b p : F) * (d (x p) / (x p : F)) := by
  have pow (p : S) : d ((x p : F) ^ b p) / ((x p : F) ^ b p) = (b p : F) * (d (x p) / (x p : F)) := by
    rw [d.leibniz_zpow,zpow_sub₀ (x p).ne_zero,zpow_one,zsmul_eq_mul,smul_eq_mul]
    field_simp
  simp only [Units.coe_prod,Units.val_zpow_eq_zpow_val]
  generalize (univ : Finset S) = t
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert p t hp ih =>
    rw [prod_insert hp,sum_insert hp,← pow p,← ih,d.leibniz,smul_eq_mul,smul_eq_mul]
    have nt : (∏ j ∈ t, (x j : F)^b j) ≠ 0 :=
      prod_ne_zero_iff.mpr fun j _ => zpow_ne_zero _ (x j).ne_zero
    field_simp [nt,(x p).ne_zero]
    <;> ring

lemma bandDegree_charLogBound (x : S → Fˣ) (d : Derivation K F F)
    (rep : ∀ y : F, ∃ H, BandRationalDegree (fun p => (x p : F)) H y) :
    ∃ C : ℕ, ∀ b : S → ℤ, BandRationalDegree (fun p => (x p : F)) C
      (d (↑(∏ p, x p ^ b p : Fˣ) : F) / (↑(∏ p, x p ^ b p : Fˣ) : F)) := by
  classical
  choose degree bound using fun p => rep (d (x p) / (x p : F))
  let C := (univ : Finset S).sup degree
  refine ⟨Fintype.card S * C,fun b => ?_⟩
  rw [bandDegree_charLog x d b]
  convert bandDegree_sum (x := fun p => (x p : F)) univ
      (fun p => (b p : F)*(d (x p) / (x p : F))) C ?_ using 1
  · simp
  · intro p hp
    have cb : BandRationalDegree (fun p => (x p : F)) 0 (b p : F) := by
      simpa using bandDegree_const (x := fun p => (x p : F)) (b p : K)
    simpa using bandDegree_mul cb (bandDegree_mono (le_sup hp) (bound p))

end ArticleI.Manuscript
