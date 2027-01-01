import Core.Growth
noncomputable section
namespace II108
open II105 II106 II107 Finset
open scoped Classical
variable {K : Type} [Field K] [CharZero K] {l q : ℕ} [Fact l.Prime]
    {I : Type} {G : I → Type} (t : Data l q I G) {N : I → Set (K × K)}

def fits (S : Finset (Polynomial K)) (x y : K) := ∃ p ∈ S, y = p.eval x
theorem fits.add {P Q : Finset (Polynomial K)} {x y z : K} (h : fits P x y) (k : fits Q x z) :
    fits (image₂ (·+·) P Q) x (y+z) := by
  obtain ⟨p,hp,rfl⟩ := h
  obtain ⟨r,hr,rfl⟩ := k
  exact ⟨p+r,mem_image₂.mpr ⟨p,hp,r,hr,rfl⟩,by simp⟩

theorem finiteSums {J : Type} (s : Finset J) (p : J → Finset (Polynomial K)) :
    ∃ S : Finset (Polynomial K), ∀ (x : K) (f : J → K),
      (∀ j ∈ s, fits (p j) x (f j)) → fits S x (∑ j ∈ s, f j) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨{0},fun x f _ => ⟨0,by simp,by simp⟩⟩
  | insert j s hj ih =>
    obtain ⟨S,hS⟩ := ih
    refine ⟨image₂ (·+·) (p j) S,fun x f h => ?_⟩
    rw [sum_insert hj]
    exact (h j (by simp)).add (hS x f (fun i hi => h i (by simp [hi])))

def opt (a : K) (p : Polynomial K) : Finset (Polynomial K) := {0,Polynomial.C a * p}
theorem fitsOpt (a x : K) (p : Polynomial K) (b : Block N) (g : G b.1) (n i r s : ℕ)
    (u : Index q G N) :
    fits (opt a p) x (((a*p.eval x) • shifted N b g n i r s).2 u) := by
  change fits _ _ (a*p.eval x * (shifted N b g n i r s).2 u)
  rw [shiftAt]
  split
  · exact ⟨Polynomial.C a * p,by simp [opt],by simp⟩
  · exact ⟨0,by simp [opt],by simp⟩

theorem options (b : Block N) (j d i : ℕ) :
    ∃ S : Finset (Polynomial K), ∀ (α : K) h (z u : Index q G N),
      z.val.1 = b → (jet z).1 = j →
      fits S (α^(q^h*lab z)) ((part t α h z d i).2 u) := by
  let a := (j.choose i:K) * ((q*d:ℕ):K)^i
  let pp := fun p : Polynomial K => opt a (euler^[j-i] p)
  let A := pp (weight t b.1 b.2.val d)
  let B := pp (liftP K (t.B b.1))
  let D := pp (liftP K (t.D b.1))
  refine ⟨image₂ (·+·) (image₂ (·+·) A B) D,?_⟩
  intro α h z u e ej
  subst b j
  simp only [part,Prod.snd_add,Finsupp.add_apply]
  apply fits.add
  · apply fits.add
    · exact fitsOpt _ _ _ _ _ _ _ _ _ _
    · split
      · exact fitsOpt _ _ _ _ _ _ _ _ _ _
      · exact ⟨0,by simp [B,pp,opt],by simp⟩
  · split
    · exact fitsOpt _ _ _ _ _ _ _ _ _ _
    · exact ⟨0,by simp [D,pp,opt],by simp⟩

theorem matrixOptions (b : Block N) (j : ℕ) :
    ∃ S : Finset (Polynomial K), ∀ (α : K) h (z u : Index q G N),
      z.val.1 = b → (jet z).1 = j →
      fits S (α^(q^h*lab z)) ((row t N α h z).2 u) := by
  choose p hp using options t b j
  choose R hR using fun d => finiteSums (range (j+1)) (p d)
  obtain ⟨S,hS⟩ := finiteSums (alphabet t b.1) R
  refine ⟨S,fun α h z u e ej => ?_⟩
  rw [entry,e,ej]
  exact hS _ _ fun d _ => hR d _ _ fun i _ => hp d i _ _ _ _ e ej

def inputPair (z : Σ b : Block N, G b.1) (a : Jet) : Polynomial K × Polynomial K :=
  if a.2.1 = 0 ∧ a.2.2 = 0 then
    diff^[a.1] (liftP K (t.p z.1.1 z.2),
      (1-Polynomial.X^(t.a z.1.1 z.2))^(t.b z.1.1 z.2)) else (0,1)
theorem pairRegular [Algebra K ℂ] (z : Σ b : Block N, G b.1) (a : Jet)
    (x : K) (hz : ‖algebraMap K ℂ x‖ < 1) :
    (inputPair t z a).2.eval x ≠ 0 := by
  unfold inputPair
  split
  · generalize a.1 = j
    let i := z.1.1
    let g := z.2
    let p := (liftP K (t.p i g), (1-Polynomial.X^(t.a i g) : Polynomial K)^(t.b i g))
    change (diff^[j] p).2.eval x ≠ 0
    induction j with
    | zero =>
      have ha := ((t.ok i).2.2.2.2 g).2.2.1
      have ne : x^(t.a i g) ≠ 1 := by
        intro he
        have lt := pow_lt_one₀ (norm_nonneg _) hz ha.ne'
        rw [← norm_pow,← map_pow,he,map_one,norm_one] at lt
        exact lt.false
      simpa [p] using pow_ne_zero (t.b i g) (sub_ne_zero.mpr (Ne.symm ne))
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      simpa [diff] using pow_ne_zero 2 ih
  · simp
theorem constantRow (α : K) (h : ℕ) (z : Index q G N) :
    let p := inputPair t (tag z) (jet z)
    (row t N α h z).1 = p.1.eval (α^(q^h*lab z)) / p.2.eval (α^(q^h*lab z)) := by
  have zero (d i) : (part t α h z d i).1 = 0 := by
    unfold part shifted
    dsimp only
    split_ifs <;> simp [coordinate]
  let p := inputPair t (tag z) (jet z)
  change ((_, (0 : Index q G N →₀ K)) +
    ∑ d ∈ alphabet t z.val.1.1, ∑ i ∈ range ((jet z).1+1), part t α h z d i).1 = _
  simp only [Prod.fst_add,Prod.fst_sum,zero,sum_const_zero,add_zero]
  dsimp only [inputPair,tag,jet,lab]
  split <;> simp
