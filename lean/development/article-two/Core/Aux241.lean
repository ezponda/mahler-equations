import Core.Extract240
noncomputable section
namespace II241
open II105 II106 II107 II108 II150 II151 II153 II154 II155 II156 II157 II159 II232 II236 II237 Finset MvPolynomial
open scoped Classical
variable {K L : Type} [Field K] [CharZero K] [NormedField L]
    {l q J : ℕ} [hp : Fact l.Prime] [NormedAlgebra ℚ_[l] L]
    {j : K →+* L} {I : Type} {G : I → Type} {t : Data l q I G}
    {C S : Type} [Field C] [Algebra (ZMod l) C] [CharP C l]
    [IsAlgClosed C] [Algebra.IsAlgebraic (ZMod l) C] [Fintype S]
def dummy (I K : Type) [Field K] : I → Set (K × K) := fun _ => {(1,0)}
def aux (K : Type) [Field K] (b : Σ i, G i) (x : ℕ) (h : valid l q x) :
    Index q G (dummy I K) :=
  ⟨⟨⟨b.1,⟨(1,0),rfl⟩⟩,b.2,x,0,0,0⟩,h.1,h.2.of_dvd_right (dvd_mul_right _ _)⟩
variable (b : S → Σ i, G i) (x : S → ℕ) (h : ∀ i, valid l q (x i))
def list (K : Type) [Field K] (h : ∀ i, valid l q (x i)) (b : S → Σ i, G i)
    (r : Fin (Fintype.card S)) :=
  let i := (Fintype.equivFin S).symm r
  aux K (b i) (x i) (h i)
def tags (K : Type) [Field K] (h : ∀ i, valid l q (x i)) (b : S → Σ i, G i) :=
  univ.image (tag ∘ list x K h b)
set_option maxHeartbeats 1500000 in
theorem large (w : Setup C q) (loc : Local21 t w.world) (cop : q.Coprime l)
    (d : Pair l j (tags x K h b) J) (a : Model t d) (co : Coherent w.a.pos a)
    (k n : S → ℕ) (ord : ∀ i, k i ≤ J) (inj : Function.Injective (fun i => (b i,x i,k i))) :
    Function.Injective (eval₂Hom w.world.inc (II232.read (fun z : S × Rect d.P d.Q => n z.1)
      (fun z => F j w.world (obs _ (h z.1).1 (k z.1) (II159.raw a (b z.1) z.2))))) := by
  let u := list x K h b
  let M := univ.sup x + l^(univ.sup n)
  have size (i) : x i ≤ M := (le_sup (f:=x) (mem_univ i)).trans (Nat.le_add_right _ _)
  have ln (i) : n i ≤ Nat.log l M + 1 := by
    have le : univ.sup n ≤ Nat.log l M :=
      Nat.le_log_of_pow_le hp.out.one_lt (Nat.le_add_left _ _)
    exact (le_sup (f:=n) (mem_univ i)).trans (by omega)
  let g : Grid t j u M J := {
    par := a.par
    startSet := univ.image (lab ∘ u)
    small := le_rfl
    init := by
      intro v hv
      obtain ⟨i,_,rfl⟩ := mem_image.mp hv
      exact ⟨h ((Fintype.equivFin S).symm i),size _⟩
    cover := fun i => ⟨_,mem_image_of_mem _ (mem_univ i),0,Nat.zero_le _,by simp⟩ }
  have sub : activeBlocks u ⊆ projected (tags x K h b) := by
    intro z hz
    obtain ⟨i,_,rfl⟩ := mem_image.mp hz
    exact mem_image.mpr ⟨tag (u i),mem_image_of_mem _ (mem_univ i),rfl⟩
  obtain ⟨B,hB⟩ := II159.fits t a
  choose D P h0 hd hP rep using fun k => II159.clear C _ (hB g rfl sub (g.columns.index k).1)
    _ (g.columns.index k).2.isLt
  let r : LocalRows C g.columns.dim := ⟨D,P,fun i => (h0 i).trans_ne one_ne_zero⟩
  have gen := (II209.generic g a rfl r rep w loc cop co).2
  apply II240.starts g a rfl w.world gen b x k n (fun i => (h i).1) inj _ _ ord ln
  · intro i
    exact mem_image.mpr ⟨Fintype.equivFin S i,mem_univ _,by simp [u,list,blk,aux]⟩
  · intro i
    exact mem_image.mpr ⟨Fintype.equivFin S i,mem_univ _,by simp [u,list,lab,aux]⟩
end II241
