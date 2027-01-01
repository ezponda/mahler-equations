import Core.Towers
noncomputable section
namespace II108
open II105 II106 II107 Finset
open scoped Classical
variable {K : Type} [Field K] [CharZero K] {l q : ℕ} [Fact l.Prime]
    {I : Type} {G : I → Type} {t : Data l q I G} {N : I → Set (K × K)}
    {α : K} {H : ℕ}
theorem boxNext (A : Finset ℕ) {n k m d : ℕ}
    (hm : m ∈ labelBox (fun a : A => a.val) n k) (hd : d ∈ A) :
    m*d ∈ labelBox (fun a : A => a.val) n (k+1) := by
  obtain ⟨e,_,rfl⟩ := mem_image.mp hm
  let i : A := ⟨d,hd⟩
  let c := fun j : A => (e j).val + if j = i then 1 else 0
  have hc : ∀ j, c j ≤ k+1 := by
    intro j
    have := (e j).isLt
    unfold c;split <;> omega
  have eq : n * ∏ j : A, j.val ^ c j = n * (∏ j : A, j.val ^ (e j).val) * d := by
    simp only [c,pow_add,prod_mul_distrib,mul_assoc]
    rw [prod_eq_single i (f := fun j : A => j.val ^ (if j = i then 1 else (0:ℕ)))]
    · simp [i]
    · intro j _ hj; simp [hj]
    · simp
  rw [← eq]
  exact labelBox_mem _ _ _ c hc

variable (s : Finset (Good t N α H))
def letters := s.biUnion fun z => alphabet t z.val.val.1.1
def tag (u : Index q G N) : Σ b : Block N, G b.1 := ⟨u.val.1,u.val.2.1⟩
def base := s.sup (fun u => lab u.val) + 1
def grow := (letters s).sup id + 1

theorem reach (act : active t N) (k) (u) (hu : u ∈ levels s k) :
    ∃ z ∈ s, tag u.val = tag z.val ∧
      (jet u.val).1 ≤ (jet z.val).1 ∧ (jet u.val).2.1 ≤ (jet z.val).2.1 ∧
      (jet u.val).2.2 ≤ (jet z.val).2.2 ∧
      lab u.val ∈ labelBox (fun d : letters s => d.val) (lab z.val) k ∧
      lab u.val ≤ base s * grow s ^ k := by
  induction k generalizing u with
  | zero =>
    refine ⟨u,hu,rfl,le_rfl,le_rfl,le_rfl,?_,?_⟩
    · simpa using labelBox_mem (fun d : letters s => d.val) (lab u.val) 0 (fun _ => 0) (fun _ => le_rfl)
    · rw [pow_zero,mul_one]
      exact le_trans (le_sup (f := fun u => lab u.val) hu) (Nat.le_succ _)
  | succ k ih =>
    obtain ⟨v,hv,hch⟩ := mem_biUnion.mp hu
    obtain ⟨z,hz,ht,hj,hr,hs,hm,hb⟩ := ih v hv
    obtain ⟨d,hd,_,eq,ji,ri,si⟩ := support t act α _ v.val u.val ((child k v u).mp hch)
    have de : d ∈ letters s := by
      have es : v.val.val.1 = z.val.val.1 := by have e0 := congrArg Sigma.fst ht;exact e0
      exact mem_biUnion.mpr ⟨z,hz,by rw [← es];exact hd⟩
    have tagEq : tag u.val = tag v.val := by
      have he := congrArg (fun w : Coord G N => (⟨w.1,w.2.1⟩ : Σ b : Block N, G b.1)) eq
      exact he
    have labEq : lab u.val = lab v.val * d := congrArg (fun w : Coord G N => w.2.2.1) eq
    refine ⟨z,hz,tagEq.trans ht,ji.trans hj,ri.trans hr,si.trans hs,?_,?_⟩
    · rw [labEq]; exact boxNext _ hm de
    · rw [labEq,pow_succ,← mul_assoc]
      exact Nat.mul_le_mul hb (le_trans (le_sup (f := id) de) (Nat.le_succ _))

def encode (z : Good t N α H) := (tag z.val,jet z.val,lab z.val)
theorem encInj : Function.Injective (encode (t := t) (N := N) (α := α) (H := H)) := by
  rintro ⟨⟨⟨b,g,n,j,r,w⟩,h⟩,p⟩ ⟨⟨⟨b',g',n',j',r',w'⟩,h'⟩,p'⟩ e
  have eb : b = b' := congrArg (fun a => a.1.1) e
  subst b'
  simp [encode,tag,jet,lab] at e
  obtain ⟨rfl,⟨rfl,rfl,rfl⟩,rfl⟩ := e
  rfl
def jets (z : Good t N α H) :=
  range ((jet z.val).1+1) ×ˢ (range ((jet z.val).2.1+1) ×ˢ range ((jet z.val).2.2+1))
def fixed := ∑ z ∈ s, (jets z).card
theorem cardinal (act : active t N) (k) :
    (levels s k).card ≤ fixed s * (k+1)^(letters s).card := by
  let box := fun z : Good t N α H =>
    ({tag z.val} : Finset _) ×ˢ (jets z ×ˢ labelBox (fun d : letters s => d.val) (lab z.val) k)
  have sub : (levels s k).image encode ⊆ s.biUnion box := by
    intro a ha
    obtain ⟨u,hu,rfl⟩ := mem_image.mp ha
    obtain ⟨z,hz,ht,hj,hr,hs,hm,_⟩ := reach s act k u hu
    exact mem_biUnion.mpr ⟨z,hz,mem_product.mpr ⟨mem_singleton.mpr ht,mem_product.mpr
      ⟨mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hj),mem_product.mpr
        ⟨mem_range.mpr (Nat.lt_succ_of_le hr),mem_range.mpr (Nat.lt_succ_of_le hs)⟩⟩,hm⟩⟩⟩
  rw [← card_image_of_injective _ encInj]
  apply le_trans (card_le_card sub)
  apply le_trans card_biUnion_le
  rw [fixed,sum_mul]
  apply sum_le_sum
  intro z _
  simp only [box,card_product,card_singleton,one_mul]
  exact Nat.mul_le_mul_left _ (by simpa using labelBox_card (fun d : letters s => d.val) (lab z.val) k)
theorem sizePoly (act : active t N) (hq : 2 ≤ q) (hl : Nat.Coprime q l) :
    ∃ p : Polynomial ℝ, ∀ k : ℕ, ((tower s act hq hl).size k : ℝ) ≤ p.eval (k:ℝ) := by
  refine ⟨Polynomial.C (fixed s : ℝ) * (Polynomial.X + 1)^(letters s).card,fun k => ?_⟩
  simp only [tower,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,
    Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_one]
  exact_mod_cast cardinal s act k

theorem logPoly (act : active t N) (k) (u) (hu : u ∈ levels s k) :
    Real.log (lab u.val) ≤ Real.log (base s) + (k:ℝ) * Real.log (grow s) := by
  obtain ⟨_,_,_,_,_,_,_,hb⟩ := reach s act k u hu
  have hp : 0 < (lab u.val : ℝ) := by exact_mod_cast u.val.property.1
  have ht := Real.log_le_log hp (Nat.cast_le (α := ℝ) |>.mpr hb)
  simpa only [Nat.cast_mul,Nat.cast_pow,Real.log_mul (show (base s : ℝ) ≠ 0 by unfold base; positivity)
    (show (grow s : ℝ)^k ≠ 0 by unfold grow; positivity),Real.log_pow] using ht
