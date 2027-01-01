import ArticleOne.I4ContactoAngleFejerMass
open Real Finset
open scoped Classical
namespace I4Contacto.Angles
noncomputable section

def forwardRealMean (n : ℕ) (f : ℕ → ℝ) : ℝ :=
  (n:ℝ)⁻¹ * ∑ a : Fin n, f (a.val+1)

theorem fejer_neg (n : ℕ) (x : ℝ) : fejer n (-x) = fejer n x := by
  have eq : phaseAverage n (-x) = (starRingEnd ℂ) (phaseAverage n x) := by
    simp only [phaseAverage,Complex.real_smul,Complex.ofReal_inv,Complex.ofReal_natCast,map_mul,map_inv₀,
      Complex.conj_natCast,map_sum,phaseExp_conj,mul_neg]
  simp [fejer,eq]

theorem pairMean_upper {n : ℕ} (hn : 0 < n) (W : ℤ → ℝ)
    (nonneg : ∀ l, 0 ≤ W l) (even : ∀ l, W (-l) = W l) :
    pairMean (fun a b : Fin n => W ((a.val:ℤ)-b.val)) ≤
      W 0 / n + 2*forwardRealMean n (fun l => W l) := by
  let pos (a : Fin n) : ℤ := a.val+1
  let P := univ.image pos
  let N := univ.image (fun a => -pos a)
  let T := ({0} : Finset ℤ) ∪ P ∪ N
  have p (z : ℤ) (lo : 0 < z) (hi : z ≤ n) : z ∈ P := by
    let a : Fin n := ⟨(z-1).toNat,by omega⟩
    exact mem_image.mpr ⟨a,mem_univ _,by dsimp [pos,a];omega⟩
  have sub (a b : Fin n) : (a.val:ℤ)-b.val ∈ T := by
    let z : ℤ := (a.val:ℤ)-b.val
    rcases lt_trichotomy 0 z with h|h|h
    · exact mem_union_left _ (mem_union_right _ (p z h (by dsimp [z];omega)))
    · exact mem_union_left _ (mem_union_left _ (mem_singleton.mpr h.symm))
    · have h' := p (-z) (by omega) (by dsimp [z];omega)
      obtain ⟨d,hd,eq⟩ := mem_image.mp h'
      exact mem_union_right _ (mem_image.mpr ⟨d,hd,by rw [eq, neg_neg]⟩)
  have size (a : Fin n) :
      ∑ b : Fin n, W ((a.val:ℤ)-b.val) ≤ W 0 + 2*(∑ b : Fin n, W (pos b)) := by
    let f (b : Fin n) : ℤ := (a.val:ℤ)-b.val
    have inj : Function.Injective f := by
      intro b c e
      apply Fin.ext
      dsimp [f] at e
      omega
    have inc : univ.image f ⊆ T := fun _ h => by
      obtain ⟨b,_,rfl⟩ := mem_image.mp h
      exact sub a b
    change (∑ b, W (f b)) ≤ _
    rw [← sum_image (f:=W) (fun _ _ _ _ hab => inj hab)]
    refine (sum_le_sum_of_subset_of_nonneg inc (fun i _ _ => nonneg i)).trans ?_
    have hp : ∑ l ∈ P, W l = ∑ b, W (pos b) := by
      unfold P
      exact sum_image (by intro a _ b _ eq; apply Fin.ext; dsimp [pos] at eq; omega)
    have hN : ∑ l ∈ N, W l = ∑ b, W (pos b) := by
      unfold N
      rw [sum_image (by intro a _ b _ eq; apply Fin.ext; dsimp [pos] at eq; omega)]
      simp only [even]
    have dP : Disjoint ({0} : Finset ℤ) P := by
      refine disjoint_left.mpr ?_
      intro l hl hl'
      obtain ⟨i,_,e⟩ := mem_image.mp hl'
      have hl₀ := mem_singleton.mp hl
      dsimp [pos] at e
      omega
    have dN : Disjoint (({0} : Finset ℤ) ∪ P) N := by
      refine disjoint_left.mpr ?_
      intro l hl hl'
      obtain ⟨j,_,e⟩ := mem_image.mp hl'
      dsimp [pos] at e
      rcases mem_union.mp hl with ha|hb
      · have hz := mem_singleton.mp ha
        omega
      obtain ⟨i,_,ei⟩ := mem_image.mp hb
      dsimp [pos] at ei
      omega
    unfold T
    rw [sum_union dN,sum_union dP,sum_singleton,hp,hN]
    ring_nf
    rfl
  unfold pairMean forwardRealMean
  refine (mul_le_mul_of_nonneg_left (sum_le_sum (fun a _ => size a)) (sq_nonneg _)).trans_eq ?_
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  have ne : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have eq : (∑ a : Fin n, W (pos a)) = ∑ a : Fin n, W (↑(a.val+1):ℤ) := by simp [pos]
  rw [eq]
  field_simp [ne]
