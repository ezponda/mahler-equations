import Core.Templates
noncomputable section
namespace II108
open II105 II106 II107 Finset Filter
open scoped Classical NumberField
variable {K : Type} [Field K] [CharZero K] {l q : ℕ} [Fact l.Prime]
    {I : Type} {G : I → Type} {t : Data l q I G} {N : I → Set (K × K)}
    {α : K} {H : ℕ} {U : Type}

def format (T : Tower K U) (β : K) :=
  ∃ (S : Finset (Polynomial K)) (R : Finset (Polynomial K × Polynomial K))
    (C r M L : ℕ), 2 ≤ L ∧ ∀ k, T.size k ≤ C*(k+1)^r ∧
      ∀ i, ∃ n : ℕ, 0 < n ∧ n ≤ M*L^k ∧
        (∃ p ∈ R, p.2.eval (β^n) ≠ 0 ∧ T.constants k i = p.1.eval (β^n) / p.2.eval (β^n)) ∧
        ∀ j, fits S (β^n) (T.matrix k i j)

def Height43 (K : Type) [Field K] [CharZero K] :=
  ∀ (U : Type) (T : Tower K U) (β : K), format T β →
    ∀ (P : MvPolynomial (Fin (T.size 0)) K), P ≠ 0 → 0 < P.totalDegree →
    ∀ E₀ : IntermediateField ℚ K, NumberField E₀ →
    ∃ E : IntermediateField ℚ K, NumberField E ∧ E₀ ≤ E ∧
      ∃ (D L : ℝ) (r : ℕ), 1 ≤ D ∧ 1 ≤ L ∧
        ∀ᶠ k in atTop, ∃ d : K, d ≠ 0 ∧
          ∀ m, ∃ x : 𝓞 E, E.val (x:E) = d * (T.push P k).coeff m ∧
            ∀ τ : E →+* ℂ, ‖τ (x:E)‖ ≤ Real.exp (cost D L P.totalDegree r k)

variable (s : Finset (Good t N α H)) (act : active t N) (hq : 2 ≤ q) (hl : Nat.Coprime q l)
theorem formatTower [Algebra K ℂ] (hz : ‖algebraMap K ℂ α‖ < 1) :
    format (tower s act hq hl) (α^(q^H)) := by
  choose S hs using matrixOptions (N := N) t
  let A := s.biUnion fun z => (jets z).biUnion fun a => S z.val.val.1 a.1
  let R := s.biUnion fun z => (jets z).image (inputPair t (tag z.val))
  have gp : 1 ≤ grow s := Nat.succ_pos _
  refine ⟨A,R,fixed s,(letters s).card,base s,q * grow s,
    hq.trans (Nat.le_mul_of_pos_right _ gp),fun k => ⟨cardinal s act k,?_⟩⟩
  intro i
  let u := (idx s k i).val
  obtain ⟨z,hz',ht,hj,hr,hw,_,hb⟩ := reach s act k (idx s k i) (enum_mem _ _)
  have he : u.val.1 = z.val.val.1 := by have hh := congrArg Sigma.fst ht;exact hh
  have hm : jet u ∈ jets z := mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hj),mem_product.mpr
      ⟨mem_range.mpr (Nat.lt_succ_of_le hr),mem_range.mpr (Nat.lt_succ_of_le hw)⟩⟩
  have pos : 0 < lab u := u.property.1
  have power : (α^(q^H))^(q^k * lab u) = α^(q^(H+k)*lab u) := by rw [pow_add,← pow_mul,mul_assoc]
  refine ⟨q^k * lab u,by positivity,?_,?_,?_⟩
  · rw [mul_pow,← mul_assoc,mul_comm (base s),mul_assoc]
    exact Nat.mul_le_mul_left _ hb
  · refine ⟨inputPair t (tag u) (jet u),?_,?_,?_⟩
    · exact mem_biUnion.mpr ⟨z,hz',mem_image.mpr ⟨_,hm,by rw [ht]⟩⟩
    · apply pairRegular
      rw [power,map_pow,norm_pow]
      exact pow_lt_one₀ (norm_nonneg _) hz (by positivity)
    · rw [power];exact constantRow t α (H+k) u
  · intro j
    rw [power]
    obtain ⟨p,hp,e⟩ := hs _ _ α (H+k) u (idx s (k+1) j).val he rfl
    exact ⟨p,mem_biUnion.mpr ⟨z,hz',mem_biUnion.mpr ⟨jet u,hm,hp⟩⟩,e⟩
