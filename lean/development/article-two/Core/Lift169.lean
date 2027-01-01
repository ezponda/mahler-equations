import Core.Frame169
import Core.Solve169
import Core.Axis169
noncomputable section
namespace II169
open II106 II150 II153 II154 II155 II156 II159 II164
open scoped Classical
variable {K L : Type} [Field K] [CharZero K] [NormedField L]
    {l q m M J : ℕ} [hp : Fact l.Prime] [NormedAlgebra ℚ_[l] L]
    {j : K →+* L} {I : Type} {G : I → Type} {N : I → Set (K × K)}
    {t : Data l q I G} {u : Fin m → Index q G N}
    {T : Tags N G} {d : Pair l j T J} {C : Type} [Field C] [Algebra (ZMod l) C]
    (g : Grid t j u M J) (a : Model t d) (gp : g.par = a.par)
    (r : LocalRows C g.columns.dim) (rep : Represents g a gp r)
    (w : Setup C q) [CharP C l] [CharP (O C) l] [IsAlgClosed C]
    (f : Frame d w) (k : Key g)
    (cop : Nat.Coprime q l) (tests : II106.tests C t) (A B : O C)
    (diag : ∀ i : Key g, ht g.columns i = ht g.columns k → ∃ A B : O C,
      ∀ x : Key g → O C, (∀ j, ht g.columns j < ht g.columns k → x j=0) →
      mix g a gp f (advance g.columns r w x) i =
        A * w.σ (mix g a gp f x i) + B * (w.σ (mix g a gp f x i))^l)
    (lead : ∀ x : Key g → O C, (∀ j, ht g.columns j < ht g.columns k → x j=0) →
      mix g a gp f (advance g.columns r w x) k =
        A * w.σ (mix g a gp f x k) + B * (w.σ (mix g a gp f x k))^l)
    (low : ∀ x : Key g → O C, (∀ j, ht g.columns j < ht g.columns k → x j=0) →
      ∀ j, ht g.columns j < ht g.columns k → advance g.columns r w x j=0)

omit [Algebra (ZMod l) C] [CharP C l] [CharP (O C) l] [IsAlgClosed C] in
private theorem preserve (D : ℕ → Mat d (O C)) (x y : Key g → O C)
    (i : Key g) (e : ∀ j, ht g.columns j = ht g.columns i → x j = y j) :
    changeV g a gp D x i = changeV g a gp D y i := by
  apply Finset.sum_congr rfl
  intro v _
  rw [e _ (ht_move g a gp i v)]

include rep cop tests diag lead low in
private theorem liftAux (x : Key g → O C)
    (hx : ∀ i : Key g, ht g.columns i ≤ ht g.columns k → i ≠ k → mix g a gp f x i = 0)
    (y : O C) (hy : A*w.σ y + B*(w.σ y)^l = mix g a gp f x k) :
    ∃ z, advance g.columns r w z = x ∧
      ∀ i : Key g, ht g.columns i ≤ ht g.columns k → mix g a gp f z i = (Pi.single k y : Key g → O C) i := by
  let U : Key g → O C := Pi.single k y
  let z := unmix g a gp f U
  have ez : mix g a gp f z = U := redo g a gp f U
  have hz (i) (hi : ht g.columns i < ht g.columns k) : z i = 0 := by
    change changeV g a gp f.D U i = 0
    apply Finset.sum_eq_zero
    intro v _
    have ne : move g a gp i v ≠ k := fun he => hi.ne ((ht_move g a gp i v).symm.trans (congrArg _ he))
    simp [U,ne]
  have eq (i : Key g) (hi : ht g.columns i ≤ ht g.columns k) :
      mix g a gp f (advance g.columns r w z) i = mix g a gp f x i := by
    by_cases h : i = k
    · subst i; rw [lead z hz,ez]; simpa [U] using hy
    rw [hx i hi h]
    rcases hi.lt_or_eq with lt|eq
    · unfold mix changeV
      apply Finset.sum_eq_zero
      intro v _
      rw [low z hz _ ((ht_move g a gp i v).trans_lt lt),mul_zero]
    obtain ⟨a',b',e⟩ := diag i eq
    rw [e z hz,ez]
    simp [U,h,hp.out.ne_zero]
  have pre (i) (hi : ht g.columns i ≤ ht g.columns k) : advance g.columns r w z i = x i := by
    have e : unmix g a gp f (mix g a gp f (advance g.columns r w z)) i =
        unmix g a gp f (mix g a gp f x) i :=
      preserve g a gp f.D _ _ i (fun j hj => eq j (hj.le.trans hi))
    rwa [undo,undo] at e
  obtain ⟨t,ht,et⟩ := solve g a gp r rep w cop tests _ z x pre
  refine ⟨t,et,fun i hi => ?_⟩
  exact (preserve g a gp f.B _ _ i (fun j hj => ht j (hj.le.trans hi))).trans (congrFun ez i)
include rep cop tests diag lead low in
theorem pureLift (x : band g a gp f k) (y : O C)
    (hy : A*w.σ y + B*(w.σ y)^l = readOut g a gp f k x) :
    ∃ z : band g a gp f k, readOut g a gp f k z = y ∧
      hom g a gp r rep w z.val = x.val := by
  obtain ⟨z,hz,eq⟩ := liftAux g a gp r rep w f k cop tests A B diag lead low
    (dec g.columns x.val) x.property y hy
  have mem : enc g.columns z ∈ band g a gp f k := by
    rw [mem_band,dec_enc]
    intro i hi h
    rw [eq i hi,Pi.single_eq_of_ne h]
  refine ⟨⟨_,mem⟩,?_,?_⟩
  · change mix g a gp f (dec g.columns (enc g.columns z)) k = _
    rw [dec_enc,eq k le_rfl]
    simp
  change enc g.columns (advance g.columns r w (dec g.columns (enc g.columns z))) = _
  rw [dec_enc,hz,enc_dec]
end II169
